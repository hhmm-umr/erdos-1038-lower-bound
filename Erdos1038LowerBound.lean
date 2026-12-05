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

public import Erdos1038LowerBound.Canonical
public import Erdos1038LowerBound.Stage1Cert
public import Erdos1038LowerBound.Stage2Tree
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Erdős Problem #1038: Lower Bound `229 / 125 = 1.832`

Proves that every nonconstant monic polynomial $f \in \mathbb{R}[X]$ whose roots are all real
and lie in $[-1, 1]$ satisfies
$$\mu(\{x \in \mathbb{R} : |f(x)| < 1\}) \ge \frac{229}{125} = 1.832,$$
improving on Terence Tao's bound $2^{4/3} - 1 \approx 1.519842$ (Dec. 2025), Hua Xu's bound
$1.806304$ (May 2026), the forum bound $1.814605$, and Carlos Toledo's bound $1.828$ (2026).

## Main Theorems

* `Erdos1038.sublevel_measure_lower_bound`: pointwise bound `229 / 125 ≤ volume {x | |f.eval x| < 1}`.
* `Erdos1038.inf_lower_bound`: infimum bound `229 / 125 ≤ ⨅ f, volume {x | |f.1.eval x| < 1}`.
* `Erdos1038.erdos_1038.variants.inf_lowerBound`: verbatim statement from
  `FormalConjectures/ErdosProblems/1038.lean` (`2 ^ (4 / 3 : ℝ) - 1 ≤ ⨅ ...`).
* `Erdos1038.inf_gt_toledo`: strict improvement over `1828 / 1000 = 1.828`.
-/

@[expose] public section

open scoped Real ENNReal
open MeasureTheory Set Polynomial
open Erdos1038.Canonical Erdos1038.Stage1Cert Erdos1038.Stage2Tree

namespace Erdos1038

private lemma ofReal_229_div_125 :
    ((229 : ENNReal) / 125) = ENNReal.ofReal ((229 : ℝ) / 125) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 125),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

/-- **Main Pointwise Lower Bound**: Every nonconstant monic polynomial `f : Polynomial ℝ`
    all of whose roots lie in `[-1, 1]` has sublevel measure at least `229 / 125 = 1.832`. -/
theorem sublevel_measure_lower_bound (f : Polynomial ℝ) (hmonic : f.Monic) (hne : f ≠ 1)
    (hroots : (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree) :
    ((229 : ENNReal) / 125) ≤ MeasureTheory.volume {x : ℝ | |f.eval x| < 1} := by
  have hf : Admissible f := ⟨hmonic, hne, hroots⟩
  obtain ⟨g, hg, hvol, hno⟩ := exists_canonical_reflection hf
  change ((229 : ENNReal) / 125) ≤ volume (sublevelSet f)
  rw [← hvol]
  by_cases hlt : volume (sublevelSet g) < 2
  · obtain ⟨cd⟩ := canonical_decomp hg hno hlt
    have hgt : (229 : ℝ) / 125 < cd.a + cd.b + cd.R + cd.s_in := by
      by_contra hnot
      have hsum : cd.a + cd.b + cd.R + cd.s_in ≤ 229 / 125 := not_lt.mp hnot
      have h1 : (357 : ℝ) / 200 < cd.a + cd.b + cd.R := stage1_lower_bound hg cd
      have hs_hi : cd.s_in ≤ 47 / 1000 := by linarith
      exact stage2_contradiction hg cd hs_hi hsum
    rw [ofReal_229_div_125]
    exact le_trans (ENNReal.ofReal_le_ofReal (le_of_lt hgt)) cd.hvol
  · have hge2 : (2 : ENNReal) ≤ volume (sublevelSet g) := not_lt.mp hlt
    have hle2 : ((229 : ENNReal) / 125) ≤ 2 := by
      rw [ofReal_229_div_125, ← ENNReal.ofReal_ofNat (n := 2)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact le_trans hle2 hge2

/-- **Main Infimum Lower Bound**: The infimum of `volume {x | |f.eval x| < 1}` over all
    admissible polynomials is at least `229 / 125 = 1.832`. -/
theorem inf_lower_bound :
    ((229 : ENNReal) / 125) ≤
      ⨅ f : {f : Polynomial ℝ // f.Monic ∧ f ≠ 1 ∧
        (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree},
        MeasureTheory.volume {x | |f.1.eval x| < 1} :=
  le_iInf fun ⟨f, hmonic, hne, hroots⟩ => sublevel_measure_lower_bound f hmonic hne hroots

/-- The infimum of `|{x ∈ ℝ : |f x| < 1}|` over all nonconstant monic polynomials `f` such that
all of its roots are real and contained in `[-1,1]` is `≥ 2 ^ (4 / 3) - 1`. -/
theorem erdos_1038.variants.inf_lowerBound : 2 ^ (4 / 3 : ℝ) - 1 ≤
    ⨅ f : {f : Polynomial ℝ // f.Monic ∧ f ≠ 1 ∧
    (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree},
    volume {x | |f.1.eval x| < 1} := by
  have hreal : (2 : ℝ) ^ (4 / 3 : ℝ) - 1 ≤ (229 : ℝ) / 125 := by
    have h2_nn : (0 : ℝ) ≤ 2 := by norm_num
    have hpow3 : ((2 : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) = 16 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2_nn]
      norm_num
    have hle : (2 : ℝ) ^ (4 / 3 : ℝ) ≤ 13 / 5 := by
      by_contra hnot
      have hgt : (13 / 5 : ℝ) < (2 : ℝ) ^ (4 / 3 : ℝ) := not_le.mp hnot
      have hcube : (13 / 5 : ℝ) ^ (3 : ℕ) < ((2 : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      rw [hpow3] at hcube
      norm_num at hcube
    linarith
  have hbound : (2 : ℝ≥0∞) ^ (4 / 3 : ℝ) - 1 ≤ ((229 : ℝ≥0∞) / 125) := by
    have hrpow : (2 : ℝ≥0∞) ^ (4 / 3 : ℝ) = ENNReal.ofReal ((2 : ℝ) ^ (4 / 3 : ℝ)) := by
      rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    have hsub : (2 : ℝ≥0∞) ^ (4 / 3 : ℝ) - 1 = ENNReal.ofReal ((2 : ℝ) ^ (4 / 3 : ℝ) - 1) := by
      rw [hrpow, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 1)]
    rw [hsub, ofReal_229_div_125]
    exact ENNReal.ofReal_le_ofReal hreal
  exact le_trans hbound inf_lower_bound

/-- **Strict Improvement over Toledo (2026)**: The infimum is strictly greater than `1828 / 1000`. -/
theorem inf_gt_toledo :
    ((1828 : ENNReal) / 1000) <
      ⨅ f : {f : Polynomial ℝ // f.Monic ∧ f ≠ 1 ∧
        (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree},
        MeasureTheory.volume {x | |f.1.eval x| < 1} := by
  have hlt : ((1828 : ENNReal) / 1000) < ((229 : ENNReal) / 125) := by
    have h1 : ((1828 : ENNReal) / 1000) = ENNReal.ofReal ((1828 : ℝ) / 1000) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1000),
          ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    rw [h1, ofReal_229_div_125]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 229 / 125)).mpr (by norm_num)
  exact lt_of_lt_of_le hlt inf_lower_bound

end Erdos1038
