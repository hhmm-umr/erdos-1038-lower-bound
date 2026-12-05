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
# Stage 1 Pure-Kernel Certificate (`a + b + R > 357 / 200`)

Proves via 122 pure-kernel `by decide` leaf certificates (1310 adaptive `t`-cells,
zero `native_decide`, zero integral blocks) that every admissible canonical polynomial
satisfies `357 / 200 < cd.a + cd.b + cd.R`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval

namespace Erdos1038.Stage1Cert

private def p0 : LeafParams :=
  ⟨233963520, 0, 1607680, 0, 1607680, 0, 0, 19452, 74847, 5701, []⟩
private theorem h0_hdr : checkLeafHeader p0 = true := by decide
private theorem h0_c0 : checkCells p0 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (1607680, false), (66339840, false), (98705920, false), (114888960, false), (118934720, false), (122980480, false), (125003360, false)] 125003360 = true := by decide
private theorem h0_c1 : checkCells p0 125003360 [(127026240, false), (129049120, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_0 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1607680 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1607680 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h0_hdr h0_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h0_hdr h0_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h0_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p1 : LeafParams :=
  ⟨233963520, 0, 1607680, 1607680, 3215360, 0, 0, 20920, 72399, 6681, []⟩
private theorem h1_hdr : checkLeafHeader p1 = true := by decide
private theorem h1_c0 : checkCells p1 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (1607680, false), (66339840, false), (98705920, false), (114888960, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_1 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1607680 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1607680 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h1_hdr h1_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h1_hdr rfl (hc0)

private def p2 : LeafParams :=
  ⟨233963520, 1607680, 2411520, 0, 803840, 0, 0, 24756, 67908, 7336, []⟩
private theorem h2_hdr : checkLeafHeader p2 = true := by decide
private theorem h2_c0 : checkCells p2 (-131072000) [((-114487040), true), ((-97902080), false), ((-64732160), false), (1607680, false), (2411520, false), (66741760, false), (98906880, false), (114989440, false), (119010080, false), (121020400, false), (123030720, false), (127051360, false)] 127051360 = true := by decide
private theorem h2_c1 : checkCells p2 127051360 [(131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_2 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1607680 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2411520 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((803840 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h2_hdr h2_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h2_hdr h2_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h2_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p3 : LeafParams :=
  ⟨233963520, 2411520, 3215360, 0, 803840, 0, 0, 22892, 70796, 6311, []⟩
private theorem h3_hdr : checkLeafHeader p3 = true := by decide
private theorem h3_c0 : checkCells p3 (-131072000) [((-122729280), true), ((-114386560), false), ((-97701120), false), ((-64330240), false), (2411520, false), (3215360, false), (67143680, false), (99107840, false), (115089920, false), (119085440, false), (123080960, true), (125078720, false)] 125078720 = true := by decide
private theorem h3_c1 : checkCells p3 125078720 [(127076480, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_3 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2411520 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((803840 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h3_hdr h3_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h3_hdr h3_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h3_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p4 : LeafParams :=
  ⟨233963520, 1607680, 2411520, 803840, 1607680, 0, 0, 24037, 68797, 7165, []⟩
private theorem h4_hdr : checkLeafHeader p4 = true := by decide
private theorem h4_c0 : checkCells p4 (-131072000) [((-114487040), true), ((-97902080), false), ((-64732160), false), (1607680, false), (2411520, false), (66741760, false), (98906880, false), (114989440, false), (119010080, false), (121020400, true), (121522980, true), (121648625, true)] 121648625 = true := by decide
private theorem h4_c1 : checkCells p4 121648625 [(121774270, true), (122025560, true), (122528140, true), (123030720, true), (124035880, false), (125041040, false), (127051360, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_4 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1607680 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2411520 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((803840 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1607680 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h4_hdr h4_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h4_hdr h4_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h4_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p5 : LeafParams :=
  ⟨233963520, 2411520, 3215360, 803840, 1607680, 0, 0, 25695, 66561, 7745, []⟩
private theorem h5_hdr : checkLeafHeader p5 = true := by decide
private theorem h5_c0 : checkCells p5 (-131072000) [((-122729280), true), ((-114386560), false), ((-97701120), false), ((-64330240), false), (2411520, false), (3215360, false), (67143680, false), (99107840, false), (115089920, false), (119085440, true), (121083200, true), (123080960, true)] 123080960 = true := by decide
private theorem h5_c1 : checkCells p5 123080960 [(125078720, false), (127076480, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_5 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2411520 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((803840 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1607680 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h5_hdr h5_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h5_hdr h5_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h5_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p6 : LeafParams :=
  ⟨233963520, 1607680, 3215360, 1607680, 2411520, 0, 0, 26244, 65330, 8427, []⟩
private theorem h6_hdr : checkLeafHeader p6 = true := by decide
private theorem h6_c0 : checkCells p6 (-131072000) [((-122779520), true), ((-114487040), false), ((-97902080), false), ((-64732160), false), (1607680, false), (3215360, false), (67143680, false), (99107840, false), (107098880, false), (115089920, false), (117087680, false), (119085440, true)] 119085440 = true := by decide
private theorem h6_c1 : checkCells p6 119085440 [(121083200, true), (123080960, true), (127076480, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_6 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1607680 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1607680 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2411520 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h6_hdr h6_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h6_hdr h6_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h6_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p7 : LeafParams :=
  ⟨233963520, 1607680, 3215360, 2411520, 3215360, 0, 0, 26075, 65378, 8546, []⟩
private theorem h7_hdr : checkLeafHeader p7 = true := by decide
private theorem h7_c0 : checkCells p7 (-131072000) [((-122779520), true), ((-114487040), false), ((-97902080), false), ((-64732160), false), (1607680, false), (3215360, false), (67143680, false), (99107840, false), (115089920, true), (119085440, true), (121083200, true), (122082080, true)] 122082080 = true := by decide
private theorem h7_c1 : checkCells p7 122082080 [(123080960, false), (125078720, false), (127076480, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_7 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1607680 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((2411520 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h7_hdr h7_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h7_hdr h7_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h7_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p8 : LeafParams :=
  ⟨233963520, 0, 1607680, 3215360, 4823040, 0, 0, 19568, 73948, 6484, []⟩
private theorem h8_hdr : checkLeafHeader p8 = true := by decide
private theorem h8_c0 : checkCells p8 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (1607680, false), (66339840, false), (98705920, false), (114888960, false), (122980480, false), (127026240, true), (129049120, false)] 129049120 = true := by decide
private theorem h8_c1 : checkCells p8 129049120 [(131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_8 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1607680 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((4823040 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h8_hdr h8_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h8_hdr h8_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h8_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p9 : LeafParams :=
  ⟨233963520, 0, 1607680, 4823040, 6430720, 0, 0, 20718, 71916, 7367, []⟩
private theorem h9_hdr : checkLeafHeader p9 = true := by decide
private theorem h9_c0 : checkCells p9 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (1607680, false), (66339840, false), (98705920, false), (114888960, false), (122980480, false), (127026240, false), (129049120, false)] 129049120 = true := by decide
private theorem h9_c1 : checkCells p9 129049120 [(131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_9 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1607680 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((4823040 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h9_hdr h9_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h9_hdr h9_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h9_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p10 : LeafParams :=
  ⟨233963520, 1607680, 3215360, 3215360, 4019200, 0, 0, 26905, 63887, 9209, []⟩
private theorem h10_hdr : checkLeafHeader p10 = true := by decide
private theorem h10_c0 : checkCells p10 (-131072000) [((-122779520), true), ((-114487040), false), ((-97902080), false), ((-64732160), false), (1607680, false), (3215360, false), (67143680, false), (99107840, false), (107098880, false), (115089920, false), (119085440, true), (123080960, true)] 123080960 = true := by decide
private theorem h10_c1 : checkCells p10 123080960 [(127076480, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_10 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1607680 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((4019200 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h10_hdr h10_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h10_hdr h10_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h10_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p11 : LeafParams :=
  ⟨233963520, 1607680, 3215360, 4019200, 4823040, 0, 0, 25999, 65081, 8920, []⟩
private theorem h11_hdr : checkLeafHeader p11 = true := by decide
private theorem h11_c0 : checkCells p11 (-131072000) [((-114487040), true), ((-97902080), false), ((-64732160), false), (1607680, false), (3215360, false), (67143680, false), (99107840, false), (115089920, false), (119085440, false), (123080960, true), (125078720, false), (127076480, false)] 127076480 = true := by decide
private theorem h11_c1 : checkCells p11 127076480 [(131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_11 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1607680 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((4019200 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((4823040 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h11_hdr h11_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h11_hdr h11_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h11_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p12 : LeafParams :=
  ⟨233963520, 1607680, 3215360, 4823040, 6430720, 0, 0, 24593, 66724, 8683, []⟩
private theorem h12_hdr : checkLeafHeader p12 = true := by decide
private theorem h12_c0 : checkCells p12 (-131072000) [((-122779520), true), ((-114487040), false), ((-97902080), false), ((-64732160), false), (1607680, false), (3215360, false), (67143680, false), (99107840, false), (115089920, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_12 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1607680 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((4823040 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h12_hdr h12_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h12_hdr rfl (hc0)

private def p13 : LeafParams :=
  ⟨233963520, 3215360, 4019200, 0, 803840, 0, 0, 25954, 66627, 7419, []⟩
private theorem h13_hdr : checkLeafHeader p13 = true := by decide
private theorem h13_c0 : checkCells p13 (-131072000) [((-122679040), true), ((-114286080), false), ((-97500160), false), ((-63928320), false), (3215360, false), (4019200, false), (67545600, false), (99308800, false), (107249600, false), (115190400, false), (117175600, false), (119160800, true)] 119160800 = true := by decide
private theorem h13_c1 : checkCells p13 119160800 [(121146000, true), (122138600, true), (123131200, false), (125116400, false), (127101600, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_13 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4019200 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((803840 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h13_hdr h13_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h13_hdr h13_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h13_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p14 : LeafParams :=
  ⟨233963520, 4019200, 4823040, 0, 401920, 0, 0, 26151, 66652, 7197, []⟩
private theorem h14_hdr : checkLeafHeader p14 = true := by decide
private theorem h14_c0 : checkCells p14 (-131072000) [((-122628800), true), ((-114185600), false), ((-97299200), false), ((-63526400), false), (4019200, false), (4823040, false), (67947520, false), (99509760, false), (107400320, false), (115290880, false), (117263520, false), (119236160, false)] 119236160 = true := by decide
private theorem h14_c1 : checkCells p14 119236160 [(121208800, true), (122195120, false), (123181440, false), (125154080, false), (127126720, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_14 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4019200 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4823040 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((401920 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h14_hdr h14_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h14_hdr h14_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h14_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p15 : LeafParams :=
  ⟨233963520, 4019200, 4823040, 401920, 803840, 0, 0, 26918, 65383, 7699, []⟩
private theorem h15_hdr : checkLeafHeader p15 = true := by decide
private theorem h15_c0 : checkCells p15 (-131072000) [((-122628800), true), ((-114185600), false), ((-97299200), false), ((-63526400), false), (4019200, false), (4823040, false), (67947520, false), (99509760, false), (107400320, false), (115290880, false), (123181440, true), (127126720, false)] 127126720 = true := by decide
private theorem h15_c1 : checkCells p15 127126720 [(131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_15 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4019200 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4823040 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((401920 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((803840 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h15_hdr h15_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h15_hdr h15_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h15_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p16 : LeafParams :=
  ⟨233963520, 3215360, 4019200, 803840, 1607680, 0, 0, 25980, 66387, 7633, []⟩
private theorem h16_hdr : checkLeafHeader p16 = true := by decide
private theorem h16_c0 : checkCells p16 (-131072000) [((-122679040), true), ((-114286080), false), ((-97500160), false), ((-63928320), false), (3215360, false), (4019200, false), (67545600, false), (99308800, false), (115190400, false), (119160800, true), (121146000, true), (122138600, true)] 122138600 = true := by decide
private theorem h16_c1 : checkCells p16 122138600 [(123131200, false), (125116400, false), (127101600, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_16 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4019200 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((803840 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1607680 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h16_hdr h16_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h16_hdr h16_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h16_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p17 : LeafParams :=
  ⟨233963520, 4019200, 4823040, 803840, 1607680, 0, 0, 27414, 64448, 8138, []⟩
private theorem h17_hdr : checkLeafHeader p17 = true := by decide
private theorem h17_c0 : checkCells p17 (-131072000) [((-122628800), true), ((-114185600), false), ((-97299200), false), ((-63526400), false), (4019200, false), (4823040, false), (67947520, false), (99509760, false), (107400320, false), (115290880, false), (123181440, true), (127126720, false)] 127126720 = true := by decide
private theorem h17_c1 : checkCells p17 127126720 [(131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_17 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4019200 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4823040 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((803840 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1607680 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h17_hdr h17_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h17_hdr h17_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h17_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p18 : LeafParams :=
  ⟨233963520, 3215360, 4019200, 1607680, 2411520, 0, 0, 26848, 64852, 8300, []⟩
private theorem h18_hdr : checkLeafHeader p18 = true := by decide
private theorem h18_c0 : checkCells p18 (-131072000) [((-114286080), true), ((-97500160), false), ((-63928320), false), (3215360, false), (4019200, false), (67545600, false), (99308800, false), (115190400, true), (119160800, false), (121146000, false), (123131200, false), (127101600, false)] 127101600 = true := by decide
private theorem h18_c1 : checkCells p18 127101600 [(131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_18 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4019200 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1607680 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2411520 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h18_hdr h18_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h18_hdr h18_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h18_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p19 : LeafParams :=
  ⟨233963520, 4019200, 4823040, 1607680, 2411520, 0, 0, 27200, 64563, 8236, []⟩
private theorem h19_hdr : checkLeafHeader p19 = true := by decide
private theorem h19_c0 : checkCells p19 (-131072000) [((-114185600), true), ((-97299200), false), ((-63526400), false), (4019200, false), (4823040, false), (67947520, false), (99509760, false), (115290880, true), (119236160, true), (121208800, false), (123181440, false), (127126720, false)] 127126720 = true := by decide
private theorem h19_c1 : checkCells p19 127126720 [(131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_19 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4019200 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4823040 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1607680 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2411520 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h19_hdr h19_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h19_hdr h19_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h19_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p20 : LeafParams :=
  ⟨233963520, 3215360, 4823040, 2411520, 3215360, 0, 0, 28105, 62747, 9149, []⟩
private theorem h20_hdr : checkLeafHeader p20 = true := by decide
private theorem h20_c0 : checkCells p20 (-131072000) [((-122679040), true), ((-114286080), false), ((-97500160), false), ((-63928320), false), (3215360, false), (4823040, false), (67947520, false), (99509760, false), (107400320, false), (115290880, false), (123181440, true), (127126720, false)] 127126720 = true := by decide
private theorem h20_c1 : checkCells p20 127126720 [(131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_20 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4823040 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((2411520 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h20_hdr h20_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h20_hdr h20_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h20_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p21 : LeafParams :=
  ⟨233963520, 4823040, 5224960, 0, 401920, 0, 0, 26035, 67052, 6913, []⟩
private theorem h21_hdr : checkLeafHeader p21 = true := by decide
private theorem h21_c0 : checkCells p21 (-131072000) [((-114085120), true), ((-97098240), false), ((-63124480), false), (4823040, false), (5224960, false), (68148480, false), (99610240, false), (115341120, false), (119273840, true), (120257020, true), (121240200, true), (121731790, true)] 121731790 = true := by decide
private theorem h21_c1 : checkCells p21 121731790 [(122223380, true), (123206560, false), (125172920, false), (127139280, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_21 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4823040 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5224960 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((401920 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h21_hdr h21_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h21_hdr h21_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h21_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p22 : LeafParams :=
  ⟨233963520, 5224960, 5626880, 0, 401920, 0, 0, 27451, 65018, 7530, []⟩
private theorem h22_hdr : checkLeafHeader p22 = true := by decide
private theorem h22_c0 : checkCells p22 (-131072000) [((-122553440), false), ((-114034880), false), ((-96997760), false), ((-62923520), false), (5224960, false), (5626880, false), (68349440, false), (99710720, false), (107551040, false), (115391360, false), (123231680, false), (127151840, false)] 127151840 = true := by decide
private theorem h22_c1 : checkCells p22 127151840 [(131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_22 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5224960 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5626880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((401920 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h22_hdr h22_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h22_hdr h22_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h22_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p23 : LeafParams :=
  ⟨233963520, 4823040, 5626880, 401920, 803840, 0, 0, 27137, 65298, 7565, []⟩
private theorem h23_hdr : checkLeafHeader p23 = true := by decide
private theorem h23_c0 : checkCells p23 (-131072000) [((-122578560), true), ((-114085120), false), ((-97098240), false), ((-63124480), false), (4823040, false), (5626880, false), (68349440, false), (99710720, false), (107551040, false), (115391360, false), (119311520, true), (121271600, false)] 121271600 = true := by decide
private theorem h23_c1 : checkCells p23 121271600 [(123231680, false), (127151840, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_23 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4823040 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5626880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((401920 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((803840 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h23_hdr h23_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h23_hdr h23_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h23_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p24 : LeafParams :=
  ⟨233963520, 4823040, 5626880, 803840, 1607680, 0, 0, 27744, 64189, 8068, []⟩
private theorem h24_hdr : checkLeafHeader p24 = true := by decide
private theorem h24_c0 : checkCells p24 (-131072000) [((-122578560), true), ((-114085120), false), ((-97098240), false), ((-63124480), false), (4823040, false), (5626880, false), (68349440, false), (99710720, false), (107551040, false), (115391360, false), (123231680, true), (127151840, false)] 127151840 = true := by decide
private theorem h24_c1 : checkCells p24 127151840 [(131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_24 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4823040 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5626880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((803840 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1607680 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h24_hdr h24_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h24_hdr h24_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h24_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p25 : LeafParams :=
  ⟨233963520, 5626880, 6430720, 0, 803840, 0, 0, 30698, 60100, 9203, []⟩
private theorem h25_hdr : checkLeafHeader p25 = true := by decide
private theorem h25_c0 : checkCells p25 (-131072000) [((-122528320), true), ((-113984640), false), ((-96897280), false), ((-62722560), false), (5626880, false), (6430720, false), (68751360, false), (99911680, false), (107701760, false), (111596800, false), (115491840, false), (119386880, false)] 119386880 = true := by decide
private theorem h25_c1 : checkCells p25 119386880 [(123281920, false), (127176960, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_25 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5626880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((803840 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h25_hdr h25_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h25_hdr h25_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h25_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p26 : LeafParams :=
  ⟨233963520, 5626880, 6430720, 803840, 1607680, 0, 0, 33237, 55903, 10860, []⟩
private theorem h26_hdr : checkLeafHeader p26 = true := by decide
private theorem h26_c0 : checkCells p26 (-131072000) [((-122528320), true), ((-113984640), false), ((-96897280), false), ((-62722560), false), (5626880, false), (6430720, false), (68751360, false), (99911680, false), (107701760, false), (111596800, false), (113544320, true), (115491840, true)] 115491840 = true := by decide
private theorem h26_c1 : checkCells p26 115491840 [(116465600, true), (117439360, true), (119386880, false), (123281920, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_26 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5626880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((803840 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1607680 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h26_hdr h26_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h26_hdr h26_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h26_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p27 : LeafParams :=
  ⟨233963520, 4823040, 6430720, 1607680, 2411520, 0, 0, 31098, 58783, 10119, []⟩
private theorem h27_hdr : checkLeafHeader p27 = true := by decide
private theorem h27_c0 : checkCells p27 (-131072000) [((-122578560), true), ((-114085120), false), ((-97098240), false), ((-63124480), false), (4823040, false), (6430720, false), (68751360, false), (99911680, false), (107701760, false), (111596800, false), (115491840, false), (119386880, false)] 119386880 = true := by decide
private theorem h27_c1 : checkCells p27 119386880 [(123281920, false), (127176960, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_27 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4823040 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1607680 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((2411520 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h27_hdr h27_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h27_hdr h27_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h27_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p28 : LeafParams :=
  ⟨233963520, 4823040, 6430720, 2411520, 3215360, 0, 0, 33285, 55076, 11638, []⟩
private theorem h28_hdr : checkLeafHeader p28 = true := by decide
private theorem h28_c0 : checkCells p28 (-131072000) [((-122578560), true), ((-114085120), false), ((-97098240), false), ((-63124480), false), (4823040, false), (6430720, false), (68751360, false), (99911680, false), (107701760, false), (111596800, false), (115491840, true), (117439360, true)] 117439360 = true := by decide
private theorem h28_c1 : checkCells p28 117439360 [(119386880, false), (123281920, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_28 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4823040 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((2411520 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h28_hdr h28_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h28_hdr h28_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h28_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p29 : LeafParams :=
  ⟨233963520, 3215360, 4823040, 3215360, 4823040, 0, 0, 28277, 62101, 9622, []⟩
private theorem h29_hdr : checkLeafHeader p29 = true := by decide
private theorem h29_c0 : checkCells p29 (-131072000) [((-122679040), true), ((-114286080), false), ((-97500160), false), ((-63928320), false), (3215360, false), (4823040, false), (67947520, false), (99509760, false), (107400320, false), (115290880, false), (119236160, true), (120222480, true)] 120222480 = true := by decide
private theorem h29_c1 : checkCells p29 120222480 [(120715640, true), (121208800, true), (122195120, true), (123181440, true), (125154080, false), (127126720, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_29 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4823040 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((4823040 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h29_hdr h29_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h29_hdr h29_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h29_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p30 : LeafParams :=
  ⟨233963520, 3215360, 4823040, 4823040, 6430720, 0, 0, 27811, 62389, 9799, []⟩
private theorem h30_hdr : checkLeafHeader p30 = true := by decide
private theorem h30_c0 : checkCells p30 (-131072000) [((-122679040), true), ((-114286080), false), ((-97500160), false), ((-63928320), false), (3215360, false), (4823040, false), (67947520, false), (99509760, false), (115290880, true), (119236160, true), (121208800, true), (121701960, true)] 121701960 = true := by decide
private theorem h30_c1 : checkCells p30 121701960 [(122195120, true), (123181440, true), (125154080, true), (127126720, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_30 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4823040 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((4823040 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h30_hdr h30_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h30_hdr h30_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h30_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p31 : LeafParams :=
  ⟨233963520, 4823040, 6430720, 3215360, 4823040, 0, 0, 28845, 61695, 9460, []⟩
private theorem h31_hdr : checkLeafHeader p31 = true := by decide
private theorem h31_c0 : checkCells p31 (-131072000) [((-122578560), true), ((-114085120), false), ((-97098240), false), ((-63124480), false), (4823040, false), (6430720, false), (68751360, false), (99911680, false), (107701760, false), (115491840, false), (119386880, true), (121334400, true)] 121334400 = true := by decide
private theorem h31_c1 : checkCells p31 121334400 [(122308160, true), (123281920, false), (125229440, false), (127176960, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_31 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4823040 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((4823040 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h31_hdr h31_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h31_hdr h31_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h31_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p32 : LeafParams :=
  ⟨233963520, 4823040, 6430720, 4823040, 6430720, 0, 0, 28706, 61458, 9836, []⟩
private theorem h32_hdr : checkLeafHeader p32 = true := by decide
private theorem h32_c0 : checkCells p32 (-131072000) [((-114085120), true), ((-97098240), false), ((-63124480), false), (4823040, false), (6430720, false), (68751360, false), (99911680, false), (115491840, false), (119386880, false), (123281920, true), (125229440, false), (127176960, false)] 127176960 = true := by decide
private theorem h32_c1 : checkCells p32 127176960 [(131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_32 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4823040 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((4823040 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h32_hdr h32_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h32_hdr h32_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h32_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p33 : LeafParams :=
  ⟨233963520, 0, 1607680, 6430720, 9646080, 0, 0, 22950, 67924, 9126, []⟩
private theorem h33_hdr : checkLeafHeader p33 = true := by decide
private theorem h33_c0 : checkCells p33 (-131072000) [((-126976000), true), ((-122880000), false), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (1607680, false), (66339840, false), (98705920, false), (114888960, false), (122980480, true), (125003360, true)] 125003360 = true := by decide
private theorem h33_c1 : checkCells p33 125003360 [(125509080, true), (125761940, true), (125888370, true), (126014800, true), (126141230, true), (126267660, true), (126520520, true), (126773380, true), (127026240, true), (127531960, true), (128037680, true), (129049120, true)] 129049120 = true := by decide
private theorem h33_c2 : checkCells p33 129049120 [(131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_33 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1607680 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((9646080 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h33_hdr h33_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h33_hdr h33_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc2 := checkCells_cons_sound h33_hdr h33_c2 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h33_hdr rfl (intervalNeg_trans hc0 (intervalNeg_trans hc1 (hc2)))

private def p34 : LeafParams :=
  ⟨233963520, 1607680, 3215360, 6430720, 8038400, 0, 0, 27493, 61929, 10578, []⟩
private theorem h34_hdr : checkLeafHeader p34 = true := by decide
private theorem h34_c0 : checkCells p34 (-131072000) [((-114487040), true), ((-97902080), false), ((-64732160), false), (1607680, false), (3215360, false), (67143680, false), (99107840, false), (115089920, false), (119085440, true), (123080960, true), (125078720, true), (127076480, false)] 127076480 = true := by decide
private theorem h34_c1 : checkCells p34 127076480 [(131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_34 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1607680 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((8038400 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h34_hdr h34_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h34_hdr h34_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h34_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p35 : LeafParams :=
  ⟨233963520, 1607680, 3215360, 8038400, 9646080, 0, 0, 28031, 60600, 11368, []⟩
private theorem h35_hdr : checkLeafHeader p35 = true := by decide
private theorem h35_c0 : checkCells p35 (-131072000) [((-114487040), true), ((-97902080), false), ((-64732160), false), (1607680, false), (3215360, false), (67143680, false), (99107840, false), (115089920, false), (123080960, true), (127076480, true), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_35 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1607680 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((8038400 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((9646080 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h35_hdr h35_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h35_hdr rfl (hc0)

private def p36 : LeafParams :=
  ⟨233963520, 0, 3215360, 9646080, 11253760, 0, 0, 25778, 63202, 11020, []⟩
private theorem h36_hdr : checkLeafHeader p36 = true := by decide
private theorem h36_c0 : checkCells p36 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (3215360, false), (67143680, false), (99107840, false), (115089920, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_36 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((9646080 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((11253760 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h36_hdr h36_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h36_hdr rfl (hc0)

private def p37 : LeafParams :=
  ⟨233963520, 0, 3215360, 11253760, 12861440, 0, 0, 28167, 58996, 12837, []⟩
private theorem h37_hdr : checkLeafHeader p37 = true := by decide
private theorem h37_c0 : checkCells p37 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (3215360, false), (67143680, false), (99107840, false), (115089920, true), (119085440, true), (123080960, true), (125078720, true)] 125078720 = true := by decide
private theorem h37_c1 : checkCells p37 125078720 [(127076480, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_37 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((11253760 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h37_hdr h37_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h37_hdr h37_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h37_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p38 : LeafParams :=
  ⟨233963520, 3215360, 4823040, 6430720, 8038400, 0, 0, 28396, 60989, 10615, []⟩
private theorem h38_hdr : checkLeafHeader p38 = true := by decide
private theorem h38_c0 : checkCells p38 (-131072000) [((-114286080), true), ((-97500160), false), ((-63928320), false), (3215360, false), (4823040, false), (67947520, false), (99509760, false), (115290880, false), (123181440, true), (127126720, true), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_38 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4823040 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((8038400 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h38_hdr h38_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h38_hdr rfl (hc0)

private def p39 : LeafParams :=
  ⟨233963520, 3215360, 4823040, 8038400, 9646080, 0, 0, 28898, 59693, 11410, []⟩
private theorem h39_hdr : checkLeafHeader p39 = true := by decide
private theorem h39_c0 : checkCells p39 (-131072000) [((-114286080), true), ((-97500160), false), ((-63928320), false), (3215360, false), (4823040, false), (67947520, false), (99509760, false), (115290880, false), (123181440, true), (127126720, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_39 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4823040 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((8038400 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((9646080 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h39_hdr h39_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h39_hdr rfl (hc0)

private def p40 : LeafParams :=
  ⟨233963520, 4823040, 6430720, 6430720, 9646080, 0, 0, 30064, 58448, 11488, []⟩
private theorem h40_hdr : checkLeafHeader p40 = true := by decide
private theorem h40_c0 : checkCells p40 (-131072000) [((-114085120), true), ((-97098240), false), ((-63124480), false), (4823040, false), (6430720, false), (68751360, false), (99911680, false), (115491840, true), (123281920, true), (125229440, true), (127176960, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_40 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4823040 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((9646080 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h40_hdr h40_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h40_hdr rfl (hc0)

private def p41 : LeafParams :=
  ⟨233963520, 3215360, 6430720, 9646080, 12861440, 0, 0, 30079, 56967, 12954, []⟩
private theorem h41_hdr : checkLeafHeader p41 = true := by decide
private theorem h41_c0 : checkCells p41 (-131072000) [((-122679040), true), ((-114286080), false), ((-97500160), false), ((-63928320), false), (3215360, false), (6430720, false), (68751360, false), (99911680, false), (115491840, true), (123281920, true), (125229440, true), (127176960, false)] 127176960 = true := by decide
private theorem h41_c1 : checkCells p41 127176960 [(131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_41 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((9646080 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h41_hdr h41_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h41_hdr h41_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h41_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p42 : LeafParams :=
  ⟨233963520, 6430720, 7234560, 0, 1607680, 0, 0, 31390, 59071, 9539, []⟩
private theorem h42_hdr : checkLeafHeader p42 = true := by decide
private theorem h42_c0 : checkCells p42 (-131072000) [((-122478080), true), ((-113884160), false), ((-96696320), false), ((-62320640), false), (6430720, false), (7234560, false), (69153280, false), (100112640, false), (107852480, false), (115592320, true), (119462240, true), (121397200, false)] 121397200 = true := by decide
private theorem h42_c1 : checkCells p42 121397200 [(123332160, false), (127202080, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_42 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((7234560 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1607680 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h42_hdr h42_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h42_hdr h42_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h42_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p43 : LeafParams :=
  ⟨233963520, 7234560, 8038400, 0, 1607680, 0, 0, 34173, 54918, 10910, []⟩
private theorem h43_hdr : checkLeafHeader p43 = true := by decide
private theorem h43_c0 : checkCells p43 (-131072000) [((-122427840), true), ((-113783680), false), ((-96495360), false), ((-61918720), false), (7234560, false), (8038400, false), (69555200, false), (100313600, false), (108003200, false), (111848000, true), (115692800, true), (116654000, true)] 116654000 = true := by decide
private theorem h43_c1 : checkCells p43 116654000 [(117615200, true), (119537600, false), (123382400, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_43 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((7234560 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((8038400 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1607680 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h43_hdr h43_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h43_hdr h43_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h43_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p44 : LeafParams :=
  ⟨233963520, 8038400, 9646080, 0, 1607680, 0, 0, 34555, 54511, 10935, []⟩
private theorem h44_hdr : checkLeafHeader p44 = true := by decide
private theorem h44_c0 : checkCells p44 (-131072000) [((-113683200), true), ((-96294400), false), ((-61516800), false), (8038400, false), (9646080, false), (70359040, false), (100715520, false), (108304640, false), (112099200, false), (115893760, true), (117791040, true), (119688320, false)] 119688320 = true := by decide
private theorem h44_c1 : checkCells p44 119688320 [(123482880, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_44 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((8038400 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((9646080 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1607680 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h44_hdr h44_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h44_hdr h44_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h44_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p45 : LeafParams :=
  ⟨233963520, 6430720, 9646080, 1607680, 3215360, 0, 0, 34206, 54108, 11686, []⟩
private theorem h45_hdr : checkLeafHeader p45 = true := by decide
private theorem h45_c0 : checkCells p45 (-131072000) [((-122478080), true), ((-113884160), true), ((-96696320), false), ((-62320640), false), (6430720, false), (9646080, false), (70359040, false), (100715520, false), (108304640, false), (112099200, true), (115893760, true), (117791040, true)] 117791040 = true := by decide
private theorem h45_c1 : checkCells p45 117791040 [(119688320, false), (123482880, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_45 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((9646080 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1607680 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h45_hdr h45_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h45_hdr h45_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h45_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p46 : LeafParams :=
  ⟨233963520, 6430720, 9646080, 3215360, 6430720, 0, 0, 34289, 52982, 12728, []⟩
private theorem h46_hdr : checkLeafHeader p46 = true := by decide
private theorem h46_c0 : checkCells p46 (-131072000) [((-122478080), true), ((-113884160), true), ((-96696320), false), ((-62320640), false), (6430720, false), (9646080, false), (70359040, false), (100715520, false), (108304640, false), (112099200, true), (115893760, true), (117791040, true)] 117791040 = true := by decide
private theorem h46_c1 : checkCells p46 117791040 [(119688320, true), (123482880, true), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_46 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((9646080 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h46_hdr h46_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h46_hdr h46_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h46_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p47 : LeafParams :=
  ⟨233963520, 9646080, 12861440, 0, 3215360, 0, 0, 35981, 52192, 11828, []⟩
private theorem h47_hdr : checkLeafHeader p47 = true := by decide
private theorem h47_c0 : checkCells p47 (-131072000) [((-113482240), true), ((-95892480), false), ((-60712960), false), (9646080, false), (12861440, false), (71966720, false), (101519360, false), (108907520, false), (116295680, true), (118142720, true), (119989760, false), (123683840, false)] 123683840 = true := by decide
private theorem h47_c1 : checkCells p47 123683840 [(131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_47 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((9646080 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h47_hdr h47_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h47_hdr h47_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h47_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p48 : LeafParams :=
  ⟨233963520, 9646080, 12861440, 3215360, 6430720, 0, 0, 36465, 50152, 13383, []⟩
private theorem h48_hdr : checkLeafHeader p48 = true := by decide
private theorem h48_c0 : checkCells p48 (-131072000) [((-113482240), true), ((-95892480), false), ((-60712960), false), (9646080, false), (12861440, false), (71966720, false), (101519360, false), (116295680, true), (119989760, false), (123683840, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_48 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((9646080 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h48_hdr h48_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h48_hdr rfl (hc0)

private def p49 : LeafParams :=
  ⟨233963520, 6430720, 9646080, 6430720, 9646080, 0, 0, 33333, 53412, 13255, []⟩
private theorem h49_hdr : checkLeafHeader p49 = true := by decide
private theorem h49_c0 : checkCells p49 (-131072000) [((-113884160), true), ((-96696320), false), ((-62320640), false), (6430720, false), (9646080, false), (70359040, false), (100715520, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_49 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((9646080 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((9646080 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h49_hdr h49_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h49_hdr rfl (hc0)

private def p50 : LeafParams :=
  ⟨233963520, 6430720, 9646080, 9646080, 12861440, 0, 0, 32385, 53889, 13726, []⟩
private theorem h50_hdr : checkLeafHeader p50 = true := by decide
private theorem h50_c0 : checkCells p50 (-131072000) [((-113884160), true), ((-96696320), false), ((-62320640), false), (6430720, false), (9646080, false), (70359040, false), (100715520, false), (115893760, false), (123482880, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_50 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((9646080 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((9646080 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h50_hdr h50_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h50_hdr rfl (hc0)

private def p51 : LeafParams :=
  ⟨233963520, 9646080, 12861440, 6430720, 12861440, 0, 0, 33725, 52923, 13352, []⟩
private theorem h51_hdr : checkLeafHeader p51 = true := by decide
private theorem h51_c0 : checkCells p51 (-131072000) [((-113482240), true), ((-95892480), false), ((-60712960), false), (9646080, false), (12861440, false), (71966720, false), (101519360, false), (116295680, true), (123683840, true), (127377920, true), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_51 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((9646080 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h51_hdr h51_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h51_hdr rfl (hc0)

private def p52 : LeafParams :=
  ⟨233963520, 0, 3215360, 12861440, 14469120, 0, 0, 28517, 57909, 13574, []⟩
private theorem h52_hdr : checkLeafHeader p52 = true := by decide
private theorem h52_c0 : checkCells p52 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (3215360, false), (67143680, false), (99107840, false), (115089920, true), (123080960, true), (127076480, true), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_52 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((12861440 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((14469120 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h52_hdr h52_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h52_hdr rfl (hc0)

private def p53 : LeafParams :=
  ⟨233963520, 0, 3215360, 14469120, 16076800, 0, 0, 28813, 56890, 14297, []⟩
private theorem h53_hdr : checkLeafHeader p53 = true := by decide
private theorem h53_c0 : checkCells p53 (-131072000) [((-114688000), true), ((-98304000), false), ((-65536000), false), (0, false), (3215360, false), (67143680, false), (99107840, false), (115089920, false), (123080960, true), (127076480, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_53 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((14469120 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((16076800 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h53_hdr h53_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h53_hdr rfl (hc0)

private def p54 : LeafParams :=
  ⟨233963520, 0, 3215360, 16076800, 19292160, 0, 0, 29566, 54734, 15700, []⟩
private theorem h54_hdr : checkLeafHeader p54 = true := by decide
private theorem h54_c0 : checkCells p54 (-131072000) [((-122880000), true), ((-114688000), false), ((-98304000), false), ((-65536000), false), (0, false), (3215360, false), (67143680, false), (99107840, false), (115089920, true), (119085440, true), (121083200, true), (122082080, true)] 122082080 = true := by decide
private theorem h54_c1 : checkCells p54 122082080 [(123080960, true), (125078720, true), (127076480, true), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_54 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((16076800 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((19292160 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h54_hdr h54_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h54_hdr h54_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h54_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p55 : LeafParams :=
  ⟨233963520, 3215360, 6430720, 12861440, 16076800, 0, 0, 30602, 54981, 14417, []⟩
private theorem h55_hdr : checkLeafHeader p55 = true := by decide
private theorem h55_c0 : checkCells p55 (-131072000) [((-114286080), true), ((-97500160), false), ((-63928320), false), (3215360, false), (6430720, false), (68751360, false), (99911680, false), (115491840, true), (123281920, true), (127176960, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_55 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((12861440 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((16076800 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h55_hdr h55_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h55_hdr rfl (hc0)

private def p56 : LeafParams :=
  ⟨233963520, 3215360, 6430720, 16076800, 19292160, 0, 0, 30944, 53225, 15831, []⟩
private theorem h56_hdr : checkLeafHeader p56 = true := by decide
private theorem h56_c0 : checkCells p56 (-131072000) [((-114286080), true), ((-97500160), false), ((-63928320), false), (3215360, false), (6430720, false), (68751360, false), (99911680, false), (115491840, false), (123281920, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_56 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((16076800 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((19292160 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h56_hdr h56_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h56_hdr rfl (hc0)

private def p57 : LeafParams :=
  ⟨233963520, 0, 6430720, 19292160, 22507520, 0, 0, 29870, 53086, 17044, []⟩
private theorem h57_hdr : checkLeafHeader p57 = true := by decide
private theorem h57_c0 : checkCells p57 (-131072000) [((-122880000), true), ((-114688000), true), ((-98304000), true), ((-65536000), false), (0, false), (6430720, false), (68751360, false), (99911680, false), (115491840, true), (123281920, true), (127176960, true), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_57 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((19292160 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((22507520 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h57_hdr h57_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h57_hdr rfl (hc0)

private def p58 : LeafParams :=
  ⟨233963520, 0, 6430720, 22507520, 25722880, 0, 0, 29521, 52465, 18014, []⟩
private theorem h58_hdr : checkLeafHeader p58 = true := by decide
private theorem h58_c0 : checkCells p58 (-131072000) [((-122880000), true), ((-114688000), true), ((-98304000), true), ((-65536000), false), (0, false), (6430720, false), (68751360, false), (99911680, false), (115491840, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_58 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((22507520 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((25722880 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h58_hdr h58_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h58_hdr rfl (hc0)

private def p59 : LeafParams :=
  ⟨233963520, 6430720, 12861440, 12861440, 19292160, 0, 0, 33013, 50962, 16024, []⟩
private theorem h59_hdr : checkLeafHeader p59 = true := by decide
private theorem h59_c0 : checkCells p59 (-131072000) [((-113884160), true), ((-96696320), true), ((-62320640), false), (6430720, false), (12861440, false), (71966720, false), (101519360, false), (116295680, true), (123683840, true), (127377920, true), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_59 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((12861440 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((19292160 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h59_hdr h59_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h59_hdr rfl (hc0)

private def p60 : LeafParams :=
  ⟨233963520, 6430720, 12861440, 19292160, 25722880, 0, 0, 33015, 48414, 18571, []⟩
private theorem h60_hdr : checkLeafHeader p60 = true := by decide
private theorem h60_c0 : checkCells p60 (-131072000) [((-96696320), true), ((-62320640), false), (6430720, false), (12861440, false), (71966720, false), (101519360, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_60 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((19292160 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((25722880 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h60_hdr h60_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h60_hdr rfl (hc0)

private def p61 : LeafParams :=
  ⟨233963520, 12861440, 19292160, 0, 6430720, 0, 0, 37399, 49760, 12841, []⟩
private theorem h61_hdr : checkLeafHeader p61 = true := by decide
private theorem h61_c0 : checkCells p61 (-131072000) [((-113080320), true), ((-95088640), true), ((-59105280), true), ((-23121920), false), (12861440, false), (19292160, false), (75182080, false), (103127040, false), (117099520, true), (118846080, true), (120592640, true), (124085760, false)] 124085760 = true := by decide
private theorem h61_c1 : checkCells p61 124085760 [(131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_61 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((12861440 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((19292160 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h61_hdr h61_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h61_hdr h61_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h61_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p62 : LeafParams :=
  ⟨233963520, 12861440, 19292160, 6430720, 12861440, 0, 0, 35554, 50525, 13921, []⟩
private theorem h62_hdr : checkLeafHeader p62 = true := by decide
private theorem h62_c0 : checkCells p62 (-131072000) [((-95088640), true), ((-59105280), false), (12861440, false), (19292160, false), (75182080, false), (103127040, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_62 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((12861440 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((19292160 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h62_hdr h62_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h62_hdr rfl (hc0)

private def p63 : LeafParams :=
  ⟨233963520, 19292160, 25722880, 0, 12861440, 0, 0, 37784, 48459, 13757, []⟩
private theorem h63_hdr : checkLeafHeader p63 = true := by decide
private theorem h63_c0 : checkCells p63 (-131072000) [((-93480960), true), ((-55889920), true), ((-18298880), false), (19292160, false), (25722880, false), (78397440, false), (104734720, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_63 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((19292160 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((25722880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h63_hdr h63_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h63_hdr rfl (hc0)

private def p64 : LeafParams :=
  ⟨233963520, 12861440, 25722880, 12861440, 25722880, 0, 0, 34837, 47794, 17368, []⟩
private theorem h64_hdr : checkLeafHeader p64 = true := by decide
private theorem h64_c0 : checkCells p64 (-131072000) [((-95088640), true), ((-59105280), true), ((-23121920), false), (12861440, false), (25722880, false), (78397440, false), (104734720, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_64 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((12861440 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((25722880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((12861440 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((25722880 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h64_hdr h64_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h64_hdr rfl (hc0)

private def p65 : LeafParams :=
  ⟨233963520, 0, 3215360, 25722880, 28938240, 0, 0, 29040, 52100, 18861, []⟩
private theorem h65_hdr : checkLeafHeader p65 = true := by decide
private theorem h65_c0 : checkCells p65 (-131072000) [((-114688000), true), ((-98304000), false), ((-65536000), false), (0, false), (3215360, false), (67143680, false), (99107840, false), (115089920, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_65 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((25722880 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((28938240 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h65_hdr h65_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h65_hdr rfl (hc0)

private def p66 : LeafParams :=
  ⟨233963520, 0, 3215360, 28938240, 32153600, 0, 0, 28062, 52634, 19304, []⟩
private theorem h66_hdr : checkLeafHeader p66 = true := by decide
private theorem h66_c0 : checkCells p66 (-131072000) [((-114688000), true), ((-98304000), false), ((-65536000), false), (0, false), (3215360, false), (67143680, false), (99107840, false), (115089920, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_66 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((28938240 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((32153600 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h66_hdr h66_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h66_hdr rfl (hc0)

private def p67 : LeafParams :=
  ⟨233963520, 3215360, 6430720, 25722880, 32153600, 0, 0, 28229, 53685, 18086, []⟩
private theorem h67_hdr : checkLeafHeader p67 = true := by decide
private theorem h67_c0 : checkCells p67 (-131072000) [((-114286080), true), ((-97500160), false), ((-63928320), false), (3215360, false), (6430720, false), (68751360, false), (99911680, false), (115491840, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_67 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((25722880 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((32153600 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h67_hdr h67_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h67_hdr rfl (hc0)

private def p68 : LeafParams :=
  ⟨233963520, 0, 6430720, 32153600, 38584320, 0, 0, 26166, 54160, 19674, []⟩
private theorem h68_hdr : checkLeafHeader p68 = true := by decide
private theorem h68_c0 : checkCells p68 (-131072000) [((-126976000), true), ((-122880000), true), ((-114688000), true), ((-98304000), true), ((-65536000), false), (0, false), (6430720, false), (68751360, false), (99911680, false), (115491840, false), (123281920, true), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_68 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((32153600 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((38584320 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h68_hdr h68_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h68_hdr rfl (hc0)

private def p69 : LeafParams :=
  ⟨233963520, 6430720, 12861440, 25722880, 32153600, 0, 0, 30801, 49847, 19351, []⟩
private theorem h69_hdr : checkLeafHeader p69 = true := by decide
private theorem h69_c0 : checkCells p69 (-131072000) [((-96696320), true), ((-62320640), false), (6430720, false), (12861440, false), (71966720, false), (101519360, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_69 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((25722880 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((32153600 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h69_hdr h69_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h69_hdr rfl (hc0)

private def p70 : LeafParams :=
  ⟨233963520, 6430720, 12861440, 32153600, 38584320, 0, 0, 29633, 49366, 21001, []⟩
private theorem h70_hdr : checkLeafHeader p70 = true := by decide
private theorem h70_c0 : checkCells p70 (-131072000) [((-96696320), true), ((-62320640), false), (6430720, false), (12861440, false), (71966720, false), (101519360, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_70 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((32153600 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((38584320 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h70_hdr h70_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h70_hdr rfl (hc0)

private def p71 : LeafParams :=
  ⟨233963520, 0, 6430720, 38584320, 45015040, 0, 0, 26169, 51765, 22066, []⟩
private theorem h71_hdr : checkLeafHeader p71 = true := by decide
private theorem h71_c0 : checkCells p71 (-131072000) [((-114688000), true), ((-98304000), true), ((-65536000), false), (0, false), (6430720, false), (68751360, false), (99911680, false), (115491840, false), (123281920, true), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_71 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((38584320 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((45015040 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h71_hdr h71_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h71_hdr rfl (hc0)

private def p72 : LeafParams :=
  ⟨233963520, 6430720, 12861440, 38584320, 45015040, 0, 0, 28494, 48815, 22691, []⟩
private theorem h72_hdr : checkLeafHeader p72 = true := by decide
private theorem h72_c0 : checkCells p72 (-131072000) [((-96696320), true), ((-62320640), false), (6430720, false), (12861440, false), (71966720, false), (101519360, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_72 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((38584320 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((45015040 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h72_hdr h72_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h72_hdr rfl (hc0)

private def p73 : LeafParams :=
  ⟨233963520, 0, 6430720, 45015040, 51445760, 0, 0, 25845, 49787, 24367, []⟩
private theorem h73_hdr : checkLeafHeader p73 = true := by decide
private theorem h73_c0 : checkCells p73 (-131072000) [((-114688000), true), ((-98304000), true), ((-65536000), false), (0, false), (6430720, false), (68751360, false), (99911680, false), (115491840, false), (123281920, true), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_73 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((45015040 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((51445760 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h73_hdr h73_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h73_hdr rfl (hc0)

private def p74 : LeafParams :=
  ⟨233963520, 6430720, 12861440, 45015040, 51445760, 0, 0, 26348, 50255, 23397, []⟩
private theorem h74_hdr : checkLeafHeader p74 = true := by decide
private theorem h74_c0 : checkCells p74 (-131072000) [((-96696320), true), ((-62320640), false), (6430720, false), (12861440, false), (71966720, false), (101519360, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_74 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((45015040 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((51445760 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h74_hdr h74_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h74_hdr rfl (hc0)

private def p75 : LeafParams :=
  ⟨233963520, 12861440, 25722880, 25722880, 38584320, 0, 0, 32431, 46999, 20570, []⟩
private theorem h75_hdr : checkLeafHeader p75 = true := by decide
private theorem h75_c0 : checkCells p75 (-131072000) [((-95088640), true), ((-59105280), true), ((-23121920), false), (12861440, false), (25722880, false), (78397440, false), (104734720, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_75 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((12861440 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((25722880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((25722880 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((38584320 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h75_hdr h75_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h75_hdr rfl (hc0)

private def p76 : LeafParams :=
  ⟨233963520, 12861440, 25722880, 38584320, 51445760, 0, 0, 27422, 51549, 21028, []⟩
private theorem h76_hdr : checkLeafHeader p76 = true := by decide
private theorem h76_c0 : checkCells p76 (-131072000) [((-95088640), true), ((-59105280), true), (12861440, false), (25722880, false), (78397440, false), (104734720, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_76 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((12861440 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((25722880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((38584320 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((51445760 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h76_hdr h76_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h76_hdr rfl (hc0)

private def p77 : LeafParams :=
  ⟨233963520, 25722880, 38584320, 0, 12861440, 0, 0, 38355, 48969, 12676, []⟩
private theorem h77_hdr : checkLeafHeader p77 = true := by decide
private theorem h77_c0 : checkCells p77 (-131072000) [((-121272320), true), ((-111472640), true), ((-91873280), true), ((-52674560), true), ((-13475840), false), (25722880, false), (38584320, false), (84828160, false), (107950080, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_77 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((25722880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((38584320 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h77_hdr h77_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h77_hdr rfl (hc0)

private def p78 : LeafParams :=
  ⟨233963520, 25722880, 38584320, 12861440, 25722880, 0, 0, 34871, 50874, 14256, []⟩
private theorem h78_hdr : checkLeafHeader p78 = true := by decide
private theorem h78_c0 : checkCells p78 (-131072000) [((-52674560), true), ((-13475840), false), (25722880, false), (38584320, false), (84828160, false), (107950080, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_78 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((25722880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((38584320 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((12861440 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((25722880 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h78_hdr h78_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h78_hdr rfl (hc0)

private def p79 : LeafParams :=
  ⟨233963520, 38584320, 51445760, 0, 25722880, 0, 0, 35592, 55438, 8970, []⟩
private theorem h79_hdr : checkLeafHeader p79 = true := by decide
private theorem h79_c0 : checkCells p79 (-131072000) [((-46243840), true), ((-3829760), false), (38584320, false), (51445760, false), (91258880, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_79 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((38584320 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((51445760 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((25722880 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h79_hdr h79_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h79_hdr rfl (hc0)

private def p80 : LeafParams :=
  ⟨233963520, 25722880, 38584320, 25722880, 51445760, 0, 0, 31001, 51817, 17182, []⟩
private theorem h80_hdr : checkLeafHeader p80 = true := by decide
private theorem h80_c0 : checkCells p80 (-131072000) [((-52674560), true), ((-13475840), false), (25722880, false), (38584320, false), (84828160, false), (107950080, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_80 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((25722880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((38584320 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((25722880 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((51445760 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h80_hdr h80_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h80_hdr rfl (hc0)

private def p81 : LeafParams :=
  ⟨233963520, 38584320, 51445760, 25722880, 51445760, 0, 0, 34457, 49253, 16290, []⟩
private theorem h81_hdr : checkLeafHeader p81 = true := by decide
private theorem h81_c0 : checkCells p81 (-131072000) [((-46243840), false), ((-3829760), false), (38584320, false), (51445760, false), (91258880, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_81 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((38584320 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((51445760 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((25722880 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((51445760 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h81_hdr h81_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h81_hdr rfl (hc0)

private def p82 : LeafParams :=
  ⟨233963520, 0, 6430720, 51445760, 57876480, 0, 0, 24626, 49446, 25928, []⟩
private theorem h82_hdr : checkLeafHeader p82 = true := by decide
private theorem h82_c0 : checkCells p82 (-131072000) [((-114688000), true), ((-98304000), true), ((-65536000), false), (0, false), (6430720, false), (68751360, false), (99911680, false), (115491840, false), (123281920, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_82 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((51445760 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((57876480 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h82_hdr h82_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h82_hdr rfl (hc0)

private def p83 : LeafParams :=
  ⟨233963520, 0, 6430720, 57876480, 64307200, 0, 0, 22389, 51268, 26343, []⟩
private theorem h83_hdr : checkLeafHeader p83 = true := by decide
private theorem h83_c0 : checkCells p83 (-131072000) [((-114688000), true), ((-98304000), true), ((-65536000), false), (0, false), (6430720, false), (68751360, false), (99911680, false), (115491840, false), (123281920, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_83 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((57876480 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((64307200 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h83_hdr h83_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h83_hdr rfl (hc0)

private def p84 : LeafParams :=
  ⟨233963520, 6430720, 12861440, 51445760, 64307200, 0, 0, 22772, 53956, 23272, []⟩
private theorem h84_hdr : checkLeafHeader p84 = true := by decide
private theorem h84_c0 : checkCells p84 (-131072000) [((-96696320), true), ((-62320640), false), (6430720, false), (12861440, false), (71966720, false), (101519360, false), (116295680, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_84 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((51445760 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((64307200 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h84_hdr h84_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h84_hdr rfl (hc0)

private def p85 : LeafParams :=
  ⟨233963520, 0, 6430720, 64307200, 70737920, 0, 0, 19859, 53968, 26173, []⟩
private theorem h85_hdr : checkLeafHeader p85 = true := by decide
private theorem h85_c0 : checkCells p85 (-131072000) [((-114688000), true), ((-98304000), true), ((-65536000), false), (0, false), (6430720, false), (68751360, false), (99911680, false), (115491840, false), (123281920, false), (127176960, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_85 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((64307200 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((70737920 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h85_hdr h85_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h85_hdr rfl (hc0)

private def p86 : LeafParams :=
  ⟨233963520, 6430720, 12861440, 64307200, 70737920, 0, 0, 18558, 58964, 22478, []⟩
private theorem h86_hdr : checkLeafHeader p86 = true := by decide
private theorem h86_c0 : checkCells p86 (-131072000) [((-96696320), true), ((-62320640), false), (6430720, false), (12861440, false), (71966720, false), (101519360, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_86 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((64307200 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((70737920 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h86_hdr h86_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h86_hdr rfl (hc0)

private def p87 : LeafParams :=
  ⟨233963520, 0, 6430720, 70737920, 73953280, 0, 0, 18217, 55300, 26483, []⟩
private theorem h87_hdr : checkLeafHeader p87 = true := by decide
private theorem h87_c0 : checkCells p87 (-131072000) [((-114688000), true), ((-98304000), true), ((-65536000), false), (0, false), (6430720, false), (68751360, false), (99911680, false), (115491840, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_87 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((70737920 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((73953280 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h87_hdr h87_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h87_hdr rfl (hc0)

private def p88 : LeafParams :=
  ⟨233963520, 0, 6430720, 73953280, 77168640, 0, 0, 16970, 56768, 26262, []⟩
private theorem h88_hdr : checkLeafHeader p88 = true := by decide
private theorem h88_c0 : checkCells p88 (-131072000) [((-114688000), true), ((-98304000), true), ((-65536000), false), (0, false), (6430720, false), (68751360, false), (99911680, false), (115491840, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_88 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((73953280 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((77168640 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h88_hdr h88_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h88_hdr rfl (hc0)

private def p89 : LeafParams :=
  ⟨233963520, 6430720, 12861440, 70737920, 77168640, 0, 0, 16260, 61801, 21939, []⟩
private theorem h89_hdr : checkLeafHeader p89 = true := by decide
private theorem h89_c0 : checkCells p89 (-131072000) [((-96696320), true), ((-62320640), false), (6430720, false), (12861440, false), (71966720, false), (101519360, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_89 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((70737920 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((77168640 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h89_hdr h89_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h89_hdr rfl (hc0)

private def p90 : LeafParams :=
  ⟨233963520, 12861440, 25722880, 51445760, 77168640, 0, 0, 12405, 84761, 2834, []⟩
private theorem h90_hdr : checkLeafHeader p90 = true := by decide
private theorem h90_c0 : checkCells p90 (-131072000) [((-95088640), true), ((-59105280), false), (12861440, false), (25722880, false), (78397440, false), (104734720, false), (117903360, false), (131072000, true)] 131072000 = true := by decide
private theorem s1_leaf_90 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((12861440 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((25722880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((51445760 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((77168640 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h90_hdr h90_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h90_hdr rfl (hc0)

private def p91 : LeafParams :=
  ⟨233963520, 0, 6430720, 77168640, 80384000, 0, 0, 15707, 58361, 25932, []⟩
private theorem h91_hdr : checkLeafHeader p91 = true := by decide
private theorem h91_c0 : checkCells p91 (-131072000) [((-114688000), true), ((-98304000), true), ((-65536000), false), (0, false), (6430720, false), (68751360, false), (99911680, false), (115491840, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_91 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((77168640 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((80384000 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h91_hdr h91_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h91_hdr rfl (hc0)

private def p92 : LeafParams :=
  ⟨233963520, 0, 6430720, 80384000, 83599360, 0, 0, 14437, 60067, 25497, []⟩
private theorem h92_hdr : checkLeafHeader p92 = true := by decide
private theorem h92_c0 : checkCells p92 (-131072000) [((-114688000), true), ((-98304000), true), ((-65536000), false), (0, false), (6430720, false), (68751360, false), (99911680, false), (115491840, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_92 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((80384000 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((83599360 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h92_hdr h92_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h92_hdr rfl (hc0)

private def p93 : LeafParams :=
  ⟨233963520, 6430720, 12861440, 77168640, 83599360, 0, 0, 14289, 64069, 21642, []⟩
private theorem h93_hdr : checkLeafHeader p93 = true := by decide
private theorem h93_c0 : checkCells p93 (-131072000) [((-96696320), true), ((-62320640), false), (6430720, false), (12861440, false), (71966720, false), (101519360, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_93 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((77168640 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((83599360 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h93_hdr h93_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h93_hdr rfl (hc0)

private def p94 : LeafParams :=
  ⟨233963520, 0, 6430720, 83599360, 86814720, 0, 0, 13183, 61834, 24983, []⟩
private theorem h94_hdr : checkLeafHeader p94 = true := by decide
private theorem h94_c0 : checkCells p94 (-131072000) [((-114688000), true), ((-98304000), true), ((-65536000), false), (0, false), (6430720, false), (68751360, false), (99911680, false), (115491840, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_94 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((83599360 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((86814720 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h94_hdr h94_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h94_hdr rfl (hc0)

private def p95 : LeafParams :=
  ⟨233963520, 0, 6430720, 86814720, 90030080, 0, 0, 12013, 63486, 24501, []⟩
private theorem h95_hdr : checkLeafHeader p95 = true := by decide
private theorem h95_c0 : checkCells p95 (-131072000) [((-114688000), true), ((-98304000), true), ((-65536000), false), (0, false), (6430720, false), (68751360, false), (99911680, false), (115491840, false), (123281920, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_95 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((86814720 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((90030080 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h95_hdr h95_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h95_hdr rfl (hc0)

private def p96 : LeafParams :=
  ⟨233963520, 6430720, 12861440, 83599360, 90030080, 0, 0, 4289, 93845, 1866, []⟩
private theorem h96_hdr : checkLeafHeader p96 = true := by decide
private theorem h96_c0 : checkCells p96 (-131072000) [((-113884160), true), ((-96696320), false), ((-62320640), false), (6430720, false), (12861440, false), (71966720, false), (101519360, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_96 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((83599360 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((90030080 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h96_hdr h96_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h96_hdr rfl (hc0)

private def p97 : LeafParams :=
  ⟨233963520, 12861440, 25722880, 77168640, 83599360, 0, 0, 11924, 88076, 0, []⟩
private theorem h97_hdr : checkLeafHeader p97 = true := by decide
private theorem h97_c0 : checkCells p97 (-131072000) [((-59105280), false), (12861440, false), (25722880, false), (78397440, false), (104734720, false), (117903360, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_97 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((12861440 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((25722880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((77168640 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((83599360 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h97_hdr h97_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h97_hdr rfl (hc0)

private def p98 : LeafParams :=
  ⟨233963520, 12861440, 19292160, 83599360, 90030080, 0, 0, 6130, 93870, 0, []⟩
private theorem h98_hdr : checkLeafHeader p98 = true := by decide
private theorem h98_c0 : checkCells p98 (-131072000) [((-95088640), false), ((-59105280), false), (12861440, false), (19292160, false), (75182080, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_98 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((12861440 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((19292160 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((83599360 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((90030080 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h98_hdr h98_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h98_hdr rfl (hc0)

private def p99 : LeafParams :=
  ⟨233963520, 0, 6430720, 90030080, 93245440, 0, 0, 11055, 64644, 24301, []⟩
private theorem h99_hdr : checkLeafHeader p99 = true := by decide
private theorem h99_c0 : checkCells p99 (-131072000) [((-130816000), true), ((-130560000), true), ((-130048000), true), ((-129536000), true), ((-129024000), true), ((-128512000), true), ((-128000000), true), ((-126976000), true), ((-125952000), true), ((-124928000), true), ((-122880000), true), ((-114688000), true)] (-114688000) = true := by decide
private theorem h99_c1 : checkCells p99 (-114688000) [((-98304000), true), ((-65536000), false), (0, false), (6430720, false), (68751360, false), (99911680, false), (115491840, false), (123281920, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_99 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((90030080 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((93245440 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h99_hdr h99_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h99_hdr h99_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h99_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p100 : LeafParams :=
  ⟨233963520, 0, 3215360, 93245440, 96460800, 0, 0, 8536, 70364, 21100, []⟩
private theorem h100_hdr : checkLeafHeader p100 = true := by decide
private theorem h100_c0 : checkCells p100 (-131072000) [((-114688000), true), ((-98304000), false), ((-65536000), false), (0, false), (3215360, false), (67143680, false), (99107840, false), (115089920, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_100 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((93245440 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((96460800 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h100_hdr h100_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h100_hdr rfl (hc0)

private def p101 : LeafParams :=
  ⟨233963520, 3215360, 6430720, 93245440, 96460800, 0, 0, 8881, 70525, 20594, []⟩
private theorem h101_hdr : checkLeafHeader p101 = true := by decide
private theorem h101_c0 : checkCells p101 (-131072000) [((-114286080), false), ((-97500160), false), ((-63928320), false), (3215360, false), (6430720, false), (68751360, false), (99911680, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_101 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((93245440 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((96460800 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h101_hdr h101_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h101_hdr rfl (hc0)

private def p102 : LeafParams :=
  ⟨233963520, 6430720, 12861440, 90030080, 96460800, 0, 0, 6089, 86397, 7514, []⟩
private theorem h102_hdr : checkLeafHeader p102 = true := by decide
private theorem h102_c0 : checkCells p102 (-131072000) [((-96696320), true), ((-62320640), false), (6430720, false), (12861440, false), (71966720, false), (101519360, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_102 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((90030080 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((96460800 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h102_hdr h102_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h102_hdr rfl (hc0)

private def p103 : LeafParams :=
  ⟨233963520, 0, 3215360, 96460800, 99676160, 0, 0, 8854, 67541, 23605, []⟩
private theorem h103_hdr : checkLeafHeader p103 = true := by decide
private theorem h103_c0 : checkCells p103 (-131072000) [((-130048000), false), ((-129536000), false), ((-129024000), true), ((-128512000), true), ((-128000000), true), ((-127488000), true), ((-126976000), true), ((-125952000), true), ((-124928000), true), ((-123904000), true), ((-122880000), true), ((-114688000), true)] (-114688000) = true := by decide
private theorem h103_c1 : checkCells p103 (-114688000) [((-98304000), true), ((-65536000), false), (0, false), (3215360, false), (67143680, false), (99107840, false), (115089920, false), (123080960, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_103 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((96460800 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((99676160 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h103_hdr h103_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  have hc1 := checkCells_cons_sound h103_hdr h103_c1 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h103_hdr rfl (intervalNeg_trans hc0 (hc1))

private def p104 : LeafParams :=
  ⟨233963520, 3215360, 6430720, 96460800, 99676160, 0, 0, 5551, 80890, 13559, []⟩
private theorem h104_hdr : checkLeafHeader p104 = true := by decide
private theorem h104_c0 : checkCells p104 (-131072000) [((-114286080), true), ((-97500160), false), ((-63928320), false), (3215360, false), (6430720, false), (68751360, false), (99911680, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_104 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3215360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((96460800 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((99676160 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h104_hdr h104_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h104_hdr rfl (hc0)

private def p105 : LeafParams :=
  ⟨233963520, 0, 3215360, 99676160, 102891520, 0, 0, 5536, 77548, 16916, []⟩
private theorem h105_hdr : checkLeafHeader p105 = true := by decide
private theorem h105_c0 : checkCells p105 (-131072000) [((-114688000), true), ((-98304000), false), ((-65536000), false), (0, false), (3215360, false), (67143680, false), (99107840, false), (115089920, false), (123080960, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_105 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3215360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((99676160 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((102891520 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h105_hdr h105_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h105_hdr rfl (hc0)

private def p106 : LeafParams :=
  ⟨233963520, 25722880, 38584320, 51445760, 64307200, 0, 0, 26126, 53069, 20805, []⟩
private theorem h106_hdr : checkLeafHeader p106 = true := by decide
private theorem h106_c0 : checkCells p106 (-131072000) [((-52674560), true), (25722880, false), (38584320, false), (84828160, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_106 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((25722880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((38584320 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((51445760 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((64307200 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h106_hdr h106_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h106_hdr rfl (hc0)

private def p107 : LeafParams :=
  ⟨233963520, 25722880, 38584320, 64307200, 70737920, 0, 0, 21476, 78524, 0, []⟩
private theorem h107_hdr : checkLeafHeader p107 = true := by decide
private theorem h107_c0 : checkCells p107 (-131072000) [((-52674560), false), (25722880, false), (38584320, false), (84828160, false), (107950080, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_107 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((25722880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((38584320 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((64307200 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((70737920 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h107_hdr h107_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h107_hdr rfl (hc0)

private def p108 : LeafParams :=
  ⟨233963520, 25722880, 32153600, 70737920, 77168640, 0, 0, 14131, 81882, 3987, []⟩
private theorem h108_hdr : checkLeafHeader p108 = true := by decide
private theorem h108_c0 : checkCells p108 (-131072000) [((-52674560), false), (25722880, false), (32153600, false), (81612800, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_108 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((25722880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((32153600 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((70737920 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((77168640 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h108_hdr h108_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h108_hdr rfl (hc0)

private def p109 : LeafParams :=
  ⟨233963520, 38584320, 45015040, 51445760, 64307200, 0, 0, 29490, 70510, 0, []⟩
private theorem h109_hdr : checkLeafHeader p109 = true := by decide
private theorem h109_c0 : checkCells p109 (-131072000) [((-46243840), false), (38584320, false), (45015040, false), (88043520, false), (109557760, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_109 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((38584320 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((45015040 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((51445760 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((64307200 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h109_hdr h109_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h109_hdr rfl (hc0)

private def p110 : LeafParams :=
  ⟨233963520, 45015040, 51445760, 51445760, 57876480, 0, 0, 21181, 78615, 204, []⟩
private theorem h110_hdr : checkLeafHeader p110 = true := by decide
private theorem h110_c0 : checkCells p110 (-131072000) [((-43028480), false), (45015040, false), (51445760, false), (91258880, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_110 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((45015040 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((51445760 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((51445760 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((57876480 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h110_hdr h110_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h110_hdr rfl (hc0)

private def p111 : LeafParams :=
  ⟨233963520, 51445760, 77168640, 0, 25722880, 0, 0, 41468, 49401, 9131, []⟩
private theorem h111_hdr : checkLeafHeader p111 = true := by decide
private theorem h111_c0 : checkCells p111 (-131072000) [((-119664640), false), ((-108257280), true), ((-96849920), true), ((-85442560), true), ((-39813120), true), (5816320, true), (51445760, false), (77168640, false), (104120320, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_111 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((51445760 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((77168640 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((25722880 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h111_hdr h111_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h111_hdr rfl (hc0)

private def p112 : LeafParams :=
  ⟨233963520, 51445760, 64307200, 25722880, 38584320, 0, 0, 31538, 64774, 3687, []⟩
private theorem h112_hdr : checkLeafHeader p112 = true := by decide
private theorem h112_c0 : checkCells p112 (-131072000) [((-39813120), false), (51445760, false), (64307200, false), (97689600, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_112 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((51445760 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((64307200 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((25722880 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((38584320 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h112_hdr h112_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h112_hdr rfl (hc0)

private def p113 : LeafParams :=
  ⟨233963520, 64307200, 70737920, 25722880, 38584320, 0, 0, 51165, 27846, 20989, []⟩
private theorem h113_hdr : checkLeafHeader p113 = true := by decide
private theorem h113_c0 : checkCells p113 (-131072000) [((-82227200), false), ((-33382400), false), (15462400, false), (64307200, false), (70737920, false), (100904960, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_113 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((64307200 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((70737920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((25722880 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((38584320 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h113_hdr h113_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h113_hdr rfl (hc0)

private def p114 : LeafParams :=
  ⟨233963520, 70737920, 77168640, 25722880, 32153600, 0, 0, 38394, 61606, 0, []⟩
private theorem h114_hdr : checkLeafHeader p114 = true := by decide
private theorem h114_c0 : checkCells p114 (-131072000) [(70737920, true), (77168640, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_114 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((70737920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((77168640 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((25722880 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((32153600 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h114_hdr h114_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h114_hdr rfl (hc0)

private def p115 : LeafParams :=
  ⟨233963520, 51445760, 64307200, 38584320, 45015040, 0, 0, 39673, 54078, 6249, []⟩
private theorem h115_hdr : checkLeafHeader p115 = true := by decide
private theorem h115_c0 : checkCells p115 (-131072000) [(51445760, false), (64307200, false), (97689600, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_115 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((51445760 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((64307200 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((38584320 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((45015040 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h115_hdr h115_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h115_hdr rfl (hc0)

private def p116 : LeafParams :=
  ⟨233963520, 51445760, 57876480, 45015040, 51445760, 0, 0, 25007, 74993, 0, []⟩
private theorem h116_hdr : checkLeafHeader p116 = true := by decide
private theorem h116_c0 : checkCells p116 (-131072000) [((-39813120), false), (51445760, false), (57876480, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_116 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((51445760 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((57876480 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((45015040 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((51445760 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h116_hdr h116_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h116_hdr rfl (hc0)

private def p117 : LeafParams :=
  ⟨233963520, 77168640, 90030080, 0, 12861440, 0, 0, 46407, 53567, 26, []⟩
private theorem h117_hdr : checkLeafHeader p117 = true := by decide
private theorem h117_c0 : checkCells p117 (-131072000) [(77168640, true), (90030080, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_117 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((77168640 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((90030080 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h117_hdr h117_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h117_hdr rfl (hc0)

private def p118 : LeafParams :=
  ⟨233963520, 77168640, 83599360, 12861440, 25722880, 0, 0, 52186, 39009, 8805, []⟩
private theorem h118_hdr : checkLeafHeader p118 = true := by decide
private theorem h118_c0 : checkCells p118 (-131072000) [(77168640, false), (83599360, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_118 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((77168640 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((83599360 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((12861440 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((25722880 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h118_hdr h118_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h118_hdr rfl (hc0)

private def p119 : LeafParams :=
  ⟨233963520, 83599360, 90030080, 12861440, 19292160, 0, 0, 48760, 51240, 0, []⟩
private theorem h119_hdr : checkLeafHeader p119 = true := by decide
private theorem h119_c0 : checkCells p119 (-131072000) [(83599360, false), (90030080, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_119 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((83599360 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((90030080 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((12861440 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((19292160 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h119_hdr h119_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h119_hdr rfl (hc0)

private def p120 : LeafParams :=
  ⟨233963520, 90030080, 96460800, 0, 12861440, 0, 0, 51546, 48454, 0, []⟩
private theorem h120_hdr : checkLeafHeader p120 = true := by decide
private theorem h120_c0 : checkCells p120 (-131072000) [(90030080, false), (96460800, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_120 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((90030080 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((96460800 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h120_hdr h120_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h120_hdr rfl (hc0)

private def p121 : LeafParams :=
  ⟨233963520, 96460800, 102891520, 0, 6430720, 0, 0, 49038, 50962, 0, []⟩
private theorem h121_hdr : checkLeafHeader p121 = true := by decide
private theorem h121_c0 : checkCells p121 (-131072000) [(96460800, false), (102891520, false), (131072000, false)] 131072000 = true := by decide
private theorem s1_leaf_121 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((96460800 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((102891520 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False := by
  have hc0 := checkCells_cons_sound h121_hdr h121_c0 cd.ha hbL hbR hRL hRR hsL hsR hsum
  exact stage1_leaf_contradiction hf cd h121_hdr rfl (hc0)

private theorem s1_sub_0 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((3215360 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_R (mid := ((3215360 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_b (mid := ((1607680 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_R (mid := ((1607680 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s1_leaf_0 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          s1_leaf_1 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hbL hbR =>
        split_R (mid := ((1607680 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          split_R (mid := ((803840 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            split_b (mid := ((2411520 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              s1_leaf_2 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hbL hbR =>
              s1_leaf_3 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hRL hRR =>
            split_b (mid := ((2411520 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              s1_leaf_4 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hbL hbR =>
              s1_leaf_5 hf cd hbL hbR hRL hRR hsL hsR hsum)))
          (fun hRL hRR =>
          split_R (mid := ((2411520 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s1_leaf_6 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s1_leaf_7 hf cd hbL hbR hRL hRR hsL hsR hsum))))
      (fun hRL hRR =>
      split_b (mid := ((1607680 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_R (mid := ((4823040 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s1_leaf_8 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          s1_leaf_9 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hbL hbR =>
        split_R (mid := ((4823040 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          split_R (mid := ((4019200 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s1_leaf_10 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s1_leaf_11 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hRL hRR =>
          s1_leaf_12 hf cd hbL hbR hRL hRR hsL hsR hsum))))
    (fun hbL hbR =>
    split_R (mid := ((3215360 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_b (mid := ((4823040 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_R (mid := ((1607680 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          split_R (mid := ((803840 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            split_b (mid := ((4019200 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              s1_leaf_13 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hbL hbR =>
              split_R (mid := ((401920 : Int) : ℝ) / (Q : ℝ)) hRL hRR
                (fun hRL hRR =>
                s1_leaf_14 hf cd hbL hbR hRL hRR hsL hsR hsum)
                (fun hRL hRR =>
                s1_leaf_15 hf cd hbL hbR hRL hRR hsL hsR hsum)))
            (fun hRL hRR =>
            split_b (mid := ((4019200 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              s1_leaf_16 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hbL hbR =>
              s1_leaf_17 hf cd hbL hbR hRL hRR hsL hsR hsum)))
          (fun hRL hRR =>
          split_R (mid := ((2411520 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            split_b (mid := ((4019200 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              s1_leaf_18 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hbL hbR =>
              s1_leaf_19 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hRL hRR =>
            s1_leaf_20 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hbL hbR =>
        split_R (mid := ((1607680 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          split_b (mid := ((5626880 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_R (mid := ((803840 : Int) : ℝ) / (Q : ℝ)) hRL hRR
              (fun hRL hRR =>
              split_R (mid := ((401920 : Int) : ℝ) / (Q : ℝ)) hRL hRR
                (fun hRL hRR =>
                split_b (mid := ((5224960 : Int) : ℝ) / (Q : ℝ)) hbL hbR
                  (fun hbL hbR =>
                  s1_leaf_21 hf cd hbL hbR hRL hRR hsL hsR hsum)
                  (fun hbL hbR =>
                  s1_leaf_22 hf cd hbL hbR hRL hRR hsL hsR hsum))
                (fun hRL hRR =>
                s1_leaf_23 hf cd hbL hbR hRL hRR hsL hsR hsum))
              (fun hRL hRR =>
              s1_leaf_24 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_R (mid := ((803840 : Int) : ℝ) / (Q : ℝ)) hRL hRR
              (fun hRL hRR =>
              s1_leaf_25 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hRL hRR =>
              s1_leaf_26 hf cd hbL hbR hRL hRR hsL hsR hsum)))
          (fun hRL hRR =>
          split_R (mid := ((2411520 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s1_leaf_27 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s1_leaf_28 hf cd hbL hbR hRL hRR hsL hsR hsum))))
      (fun hRL hRR =>
      split_b (mid := ((4823040 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_R (mid := ((4823040 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s1_leaf_29 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          s1_leaf_30 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hbL hbR =>
        split_R (mid := ((4823040 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s1_leaf_31 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          s1_leaf_32 hf cd hbL hbR hRL hRR hsL hsR hsum))))

private theorem s1_sub_1 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6430720 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((3215360 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_R (mid := ((9646080 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_b (mid := ((1607680 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        s1_leaf_33 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hbL hbR =>
        split_R (mid := ((8038400 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s1_leaf_34 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          s1_leaf_35 hf cd hbL hbR hRL hRR hsL hsR hsum)))
      (fun hRL hRR =>
      split_R (mid := ((11253760 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s1_leaf_36 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s1_leaf_37 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hbL hbR =>
    split_R (mid := ((9646080 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_b (mid := ((4823040 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_R (mid := ((8038400 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s1_leaf_38 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          s1_leaf_39 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hbL hbR =>
        s1_leaf_40 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      s1_leaf_41 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s1_sub_2 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6430720 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((6430720 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_b (mid := ((9646080 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((3215360 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_R (mid := ((1607680 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          split_b (mid := ((8038400 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_b (mid := ((7234560 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              s1_leaf_42 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hbL hbR =>
              s1_leaf_43 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            s1_leaf_44 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hRL hRR =>
          s1_leaf_45 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s1_leaf_46 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_R (mid := ((3215360 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s1_leaf_47 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s1_leaf_48 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hRL hRR =>
    split_b (mid := ((9646080 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((9646080 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s1_leaf_49 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s1_leaf_50 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      s1_leaf_51 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s1_sub_3 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((12861440 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((12861440 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((25722880 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((6430720 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_R (mid := ((19292160 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_b (mid := ((3215360 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_R (mid := ((16076800 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          split_R (mid := ((14469120 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s1_leaf_52 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s1_leaf_53 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hRL hRR =>
          s1_leaf_54 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hbL hbR =>
        split_R (mid := ((16076800 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s1_leaf_55 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          s1_leaf_56 hf cd hbL hbR hRL hRR hsL hsR hsum)))
      (fun hRL hRR =>
      split_R (mid := ((22507520 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s1_leaf_57 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s1_leaf_58 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hbL hbR =>
    split_R (mid := ((19292160 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      s1_leaf_59 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hRL hRR =>
      s1_leaf_60 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s1_sub_4 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((12861440 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((25722880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((25722880 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((12861440 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_b (mid := ((19292160 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((6430720 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s1_leaf_61 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s1_leaf_62 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      s1_leaf_63 hf cd hbL hbR hRL hRR hsL hsR hsum))
    (fun hRL hRR =>
    s1_leaf_64 hf cd hbL hbR hRL hRR hsL hsR hsum)

private theorem s1_sub_5 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((25722880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((25722880 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((51445760 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((12861440 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_R (mid := ((38584320 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_b (mid := ((6430720 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_R (mid := ((32153600 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          split_b (mid := ((3215360 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_R (mid := ((28938240 : Int) : ℝ) / (Q : ℝ)) hRL hRR
              (fun hRL hRR =>
              s1_leaf_65 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hRL hRR =>
              s1_leaf_66 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            s1_leaf_67 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hRL hRR =>
          s1_leaf_68 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hbL hbR =>
        split_R (mid := ((32153600 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s1_leaf_69 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          s1_leaf_70 hf cd hbL hbR hRL hRR hsL hsR hsum)))
      (fun hRL hRR =>
      split_R (mid := ((45015040 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_b (mid := ((6430720 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s1_leaf_71 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          s1_leaf_72 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        split_b (mid := ((6430720 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s1_leaf_73 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          s1_leaf_74 hf cd hbL hbR hRL hRR hsL hsR hsum))))
    (fun hbL hbR =>
    split_R (mid := ((38584320 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      s1_leaf_75 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hRL hRR =>
      s1_leaf_76 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s1_sub_6 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((25722880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((51445760 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((51445760 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((25722880 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_b (mid := ((38584320 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((12861440 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s1_leaf_77 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s1_leaf_78 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      s1_leaf_79 hf cd hbL hbR hRL hRR hsL hsR hsum))
    (fun hRL hRR =>
    split_b (mid := ((38584320 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      s1_leaf_80 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hbL hbR =>
      s1_leaf_81 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s1_sub_7 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((51445760 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((51445760 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((102891520 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((25722880 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_R (mid := ((77168640 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_b (mid := ((12861440 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_R (mid := ((64307200 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          split_b (mid := ((6430720 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_R (mid := ((57876480 : Int) : ℝ) / (Q : ℝ)) hRL hRR
              (fun hRL hRR =>
              s1_leaf_82 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hRL hRR =>
              s1_leaf_83 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            s1_leaf_84 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hRL hRR =>
          split_R (mid := ((70737920 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            split_b (mid := ((6430720 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              s1_leaf_85 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hbL hbR =>
              s1_leaf_86 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hRL hRR =>
            split_b (mid := ((6430720 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              split_R (mid := ((73953280 : Int) : ℝ) / (Q : ℝ)) hRL hRR
                (fun hRL hRR =>
                s1_leaf_87 hf cd hbL hbR hRL hRR hsL hsR hsum)
                (fun hRL hRR =>
                s1_leaf_88 hf cd hbL hbR hRL hRR hsL hsR hsum))
              (fun hbL hbR =>
              s1_leaf_89 hf cd hbL hbR hRL hRR hsL hsR hsum))))
        (fun hbL hbR =>
        s1_leaf_90 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      split_R (mid := ((90030080 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_b (mid := ((12861440 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_R (mid := ((83599360 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            split_b (mid := ((6430720 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              split_R (mid := ((80384000 : Int) : ℝ) / (Q : ℝ)) hRL hRR
                (fun hRL hRR =>
                s1_leaf_91 hf cd hbL hbR hRL hRR hsL hsR hsum)
                (fun hRL hRR =>
                s1_leaf_92 hf cd hbL hbR hRL hRR hsL hsR hsum))
              (fun hbL hbR =>
              s1_leaf_93 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hRL hRR =>
            split_b (mid := ((6430720 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              split_R (mid := ((86814720 : Int) : ℝ) / (Q : ℝ)) hRL hRR
                (fun hRL hRR =>
                s1_leaf_94 hf cd hbL hbR hRL hRR hsL hsR hsum)
                (fun hRL hRR =>
                s1_leaf_95 hf cd hbL hbR hRL hRR hsL hsR hsum))
              (fun hbL hbR =>
              s1_leaf_96 hf cd hbL hbR hRL hRR hsL hsR hsum)))
          (fun hbL hbR =>
          split_R (mid := ((83599360 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s1_leaf_97 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            match tighten_box_int (m0i := 233963520) (bL := 12861440) (bR := 25722880) (RL := 83599360) (RR := 90030080) (sL := 0) (sR := 0) (bRe := 19292160) (RRe := 90030080) (sRe := 0) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
            | ⟨hbR', hRR', _⟩ => s1_leaf_98 hf cd hbL hbR' hRL hRR' hsL hsR hsum)))
        (fun hRL hRR =>
        split_R (mid := ((96460800 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          split_b (mid := ((6430720 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_R (mid := ((93245440 : Int) : ℝ) / (Q : ℝ)) hRL hRR
              (fun hRL hRR =>
              s1_leaf_99 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hRL hRR =>
              split_b (mid := ((3215360 : Int) : ℝ) / (Q : ℝ)) hbL hbR
                (fun hbL hbR =>
                s1_leaf_100 hf cd hbL hbR hRL hRR hsL hsR hsum)
                (fun hbL hbR =>
                s1_leaf_101 hf cd hbL hbR hRL hRR hsL hsR hsum)))
            (fun hbL hbR =>
            match tighten_box_int (m0i := 233963520) (bL := 6430720) (bR := 25722880) (RL := 90030080) (RR := 96460800) (sL := 0) (sR := 0) (bRe := 12861440) (RRe := 96460800) (sRe := 0) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
            | ⟨hbR', hRR', _⟩ => s1_leaf_102 hf cd hbL hbR' hRL hRR' hsL hsR hsum))
          (fun hRL hRR =>
          split_R (mid := ((99676160 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            split_b (mid := ((3215360 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              s1_leaf_103 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hbL hbR =>
              match tighten_box_int (m0i := 233963520) (bL := 3215360) (bR := 25722880) (RL := 96460800) (RR := 99676160) (sL := 0) (sR := 0) (bRe := 6430720) (RRe := 99676160) (sRe := 0) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
              | ⟨hbR', hRR', _⟩ => s1_leaf_104 hf cd hbL hbR' hRL hRR' hsL hsR hsum))
            (fun hRL hRR =>
            match tighten_box_int (m0i := 233963520) (bL := 0) (bR := 25722880) (RL := 99676160) (RR := 102891520) (sL := 0) (sR := 0) (bRe := 3215360) (RRe := 102891520) (sRe := 0) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
            | ⟨hbR', hRR', _⟩ => s1_leaf_105 hf cd hbL hbR' hRL hRR' hsL hsR hsum)))))
    (fun hbL hbR =>
    split_b (mid := ((38584320 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((64307200 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s1_leaf_106 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        split_R (mid := ((70737920 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s1_leaf_107 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          match tighten_box_int (m0i := 233963520) (bL := 25722880) (bR := 38584320) (RL := 70737920) (RR := 102891520) (sL := 0) (sR := 0) (bRe := 32153600) (RRe := 77168640) (sRe := 0) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
          | ⟨hbR', hRR', _⟩ => s1_leaf_108 hf cd hbL hbR' hRL hRR' hsL hsR hsum)))
      (fun hbL hbR =>
      split_b (mid := ((45015040 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        match tighten_box_int (m0i := 233963520) (bL := 38584320) (bR := 45015040) (RL := 51445760) (RR := 102891520) (sL := 0) (sR := 0) (bRe := 45015040) (RRe := 64307200) (sRe := 0) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
        | ⟨hbR', hRR', _⟩ => s1_leaf_109 hf cd hbL hbR' hRL hRR' hsL hsR hsum)
        (fun hbL hbR =>
        match tighten_box_int (m0i := 233963520) (bL := 45015040) (bR := 51445760) (RL := 51445760) (RR := 102891520) (sL := 0) (sR := 0) (bRe := 51445760) (RRe := 57876480) (sRe := 0) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
        | ⟨hbR', hRR', _⟩ => s1_leaf_110 hf cd hbL hbR' hRL hRR' hsL hsR hsum)))

private theorem s1_sub_8 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((51445760 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((102891520 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((102891520 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ)) (hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((77168640 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_R (mid := ((25722880 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      s1_leaf_111 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hRL hRR =>
      split_R (mid := ((38584320 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_b (mid := ((64307200 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s1_leaf_112 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          split_b (mid := ((70737920 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            s1_leaf_113 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hbL hbR =>
            match tighten_box_int (m0i := 233963520) (bL := 70737920) (bR := 77168640) (RL := 25722880) (RR := 38584320) (sL := 0) (sR := 0) (bRe := 77168640) (RRe := 32153600) (sRe := 0) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
            | ⟨hbR', hRR', _⟩ => s1_leaf_114 hf cd hbL hbR' hRL hRR' hsL hsR hsum)))
        (fun hRL hRR =>
        split_R (mid := ((45015040 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          match tighten_box_int (m0i := 233963520) (bL := 51445760) (bR := 77168640) (RL := 38584320) (RR := 45015040) (sL := 0) (sR := 0) (bRe := 64307200) (RRe := 45015040) (sRe := 0) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
          | ⟨hbR', hRR', _⟩ => s1_leaf_115 hf cd hbL hbR' hRL hRR' hsL hsR hsum)
          (fun hRL hRR =>
          match tighten_box_int (m0i := 233963520) (bL := 51445760) (bR := 77168640) (RL := 45015040) (RR := 102891520) (sL := 0) (sR := 0) (bRe := 57876480) (RRe := 51445760) (sRe := 0) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
          | ⟨hbR', hRR', _⟩ => s1_leaf_116 hf cd hbL hbR' hRL hRR' hsL hsR hsum))))
    (fun hbL hbR =>
    split_b (mid := ((90030080 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((12861440 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s1_leaf_117 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        split_b (mid := ((83599360 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          match tighten_box_int (m0i := 233963520) (bL := 77168640) (bR := 83599360) (RL := 12861440) (RR := 102891520) (sL := 0) (sR := 0) (bRe := 83599360) (RRe := 25722880) (sRe := 0) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
          | ⟨hbR', hRR', _⟩ => s1_leaf_118 hf cd hbL hbR' hRL hRR' hsL hsR hsum)
          (fun hbL hbR =>
          match tighten_box_int (m0i := 233963520) (bL := 83599360) (bR := 90030080) (RL := 12861440) (RR := 102891520) (sL := 0) (sR := 0) (bRe := 90030080) (RRe := 19292160) (sRe := 0) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
          | ⟨hbR', hRR', _⟩ => s1_leaf_119 hf cd hbL hbR' hRL hRR' hsL hsR hsum)))
      (fun hbL hbR =>
      split_b (mid := ((96460800 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        match tighten_box_int (m0i := 233963520) (bL := 90030080) (bR := 96460800) (RL := 0) (RR := 102891520) (sL := 0) (sR := 0) (bRe := 96460800) (RRe := 12861440) (sRe := 0) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
        | ⟨hbR', hRR', _⟩ => s1_leaf_120 hf cd hbL hbR' hRL hRR' hsL hsR hsum)
        (fun hbL hbR =>
        match tighten_box_int (m0i := 233963520) (bL := 96460800) (bR := 102891520) (RL := 0) (RR := 102891520) (sL := 0) (sR := 0) (bRe := 102891520) (RRe := 6430720) (sRe := 0) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
        | ⟨hbR', hRR', _⟩ => s1_leaf_121 hf cd hbL hbR' hRL hRR' hsL hsR hsum)))

/-- **Stage 1 Theorem**: Every admissible canonical polynomial satisfies `357 / 200 < a + b + R`. -/
theorem stage1_lower_bound {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f) :
    (357 : ℝ) / 200 < cd.a + cd.b + cd.R := by
  by_contra h
  have hle : cd.a + cd.b + cd.R ≤ (357 : ℝ) / 200 := not_lt.mp h
  have hQ : (Q : ℝ) = 131072000 := by norm_num [Q]
  have hsum : cd.a + cd.b + cd.R + 0 ≤ ((233963520 : Int) : ℝ) / (Q : ℝ) := by
    rw [hQ]; push_cast; linarith
  have hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b := by simp; exact cd.hb0
  have hbR : cd.b ≤ ((102891520 : Int) : ℝ) / (Q : ℝ) := by
    rw [hQ]; push_cast; linarith [cd.ha, cd.hR]
  have hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R := by simp; exact cd.hR
  have hRR : cd.R ≤ ((102891520 : Int) : ℝ) / (Q : ℝ) := by
    rw [hQ]; push_cast; linarith [cd.ha, cd.hb0]
  have hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ (0 : ℝ) := by norm_num
  have hsR : (0 : ℝ) ≤ ((0 : Int) : ℝ) / (Q : ℝ) := by norm_num
  exact split_b (mid := ((51445760 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => split_R (mid := ((51445760 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_b (mid := ((25722880 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => split_R (mid := ((25722880 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_b (mid := ((12861440 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => split_R (mid := ((12861440 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_b (mid := ((6430720 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => split_R (mid := ((6430720 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => s1_sub_0 hf cd hbL hbR hRL hRR hsL hsR hsum) (fun hRL hRR => s1_sub_1 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hbL hbR => s1_sub_2 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hRL hRR => s1_sub_3 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hbL hbR => s1_sub_4 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hRL hRR => s1_sub_5 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hbL hbR => s1_sub_6 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hRL hRR => s1_sub_7 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hbL hbR => s1_sub_8 hf cd hbL hbR hRL hRR hsL hsR hsum)

end Erdos1038.Stage1Cert
