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

public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Canonical Decomposition and No Two-Sided Interior Escape (Lemmas 1–2)

Let $f \in \mathbb{R}[x]$ be a nonconstant monic polynomial whose roots all lie in $[-1, 1]$,
with sublevel set $S = \{x \in \mathbb{R} : |f(x)| < 1\}$ and complement
$E = \{x \in \mathbb{R} : |f(x)| \ge 1\}$.

We prove:
1. **Lemma 1 (`no_two_sided_escape`)**: $E$ cannot intersect both $(-1, 0)$ and $(0, 1)$.
2. **Reflection symmetry (`exists_canonical_reflection`)**: Replacing $f(x)$ by
   $(-1)^{\deg f} f(-x)$ preserves all hypotheses and $|S|$, allowing us to assume
   $E \cap (-1, 0) = \emptyset$.
3. **Lemma 2 (`canonical_decomp`)**: When $E \cap (-1, 0) = \emptyset$ and $|S| < 2$, there exist
   $a \ge 1$, $b \in [0, 1)$, $R \ge 0$, $s_{\mathrm{in}} \ge 0$ with $-a, b, 1 + R \in E$,
   $a + b + R + s_{\mathrm{in}} \le |S|$, and a finite strictly increasing partition
   $b = z_0 < z_1 < \dots < z_M = 1 + R$ of $[b, 1 + R]$ with every $z_k \in E$ such that each
   open subinterval $(z_k, z_{k+1})$ lies wholly in $E$ or wholly in $S$, and every $S$-subinterval
   with $z_k < 1$ satisfies $\min(z_{k+1}, 1) - z_k \le s_{\mathrm{in}}$.
-/

@[expose] public section

open scoped Real ENNReal
open MeasureTheory Set Polynomial

namespace Erdos1038.Canonical

/-- The sublevel set $S(f) = \{x \in \mathbb{R} : |f(x)| < 1\}$. -/
def sublevelSet (f : Polynomial ℝ) : Set ℝ := {x : ℝ | |f.eval x| < 1}

/-- The escape set $E(f) = \{x \in \mathbb{R} : 1 \le |f(x)|\}$. -/
def escapeSet (f : Polynomial ℝ) : Set ℝ := {x : ℝ | 1 ≤ |f.eval x|}

/-- Admissibility predicate from `FormalConjectures/ErdosProblems/1038.lean`. -/
def Admissible (f : Polynomial ℝ) : Prop :=
  f.Monic ∧ f ≠ 1 ∧ (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree

/-- Unnormalized logarithmic potential $\sum_{r \in \mathrm{roots}(f)} \log |x - r|$. -/
noncomputable def logPot (f : Polynomial ℝ) (x : ℝ) : ℝ :=
  (f.roots.map fun r => Real.log |x - r|).sum

lemma admissible_natDegree_pos {f : Polynomial ℝ} (hf : Admissible f) : 0 < f.natDegree := by
  by_contra h
  have h0 : f.natDegree = 0 := Nat.eq_zero_of_not_pos h
  have hf1 : f = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    have hlc : f.coeff 0 = 1 := by
      simpa [Polynomial.Monic, Polynomial.leadingCoeff, h0] using hf.1
    simp [hlc]
  exact hf.2.1 hf1

lemma admissible_roots_card {f : Polynomial ℝ} (hf : Admissible f) :
    f.roots.card = f.natDegree := by
  have hfilt : (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree := hf.2.2
  have hle1 : (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card ≤ f.roots.card :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  have hle2 : f.roots.card ≤ f.natDegree := Polynomial.card_roots' f
  omega

lemma admissible_roots_mem_Icc {f : Polynomial ℝ} (hf : Admissible f) :
    ∀ r ∈ f.roots, r ∈ Set.Icc (-1 : ℝ) 1 := by
  have hcard : (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.roots.card := by
    rw [hf.2.2, admissible_roots_card hf]
  have hfilt : f.roots.filter (fun x => x ∈ Set.Icc (-1 : ℝ) 1) = f.roots :=
    Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) hcard.ge
  intro r hr
  rw [← hfilt] at hr
  exact (Multiset.mem_filter.mp hr).2

lemma admissible_eval_eq_prod {f : Polynomial ℝ} (hf : Admissible f) (x : ℝ) :
    f.eval x = (f.roots.map fun r => x - r).prod := by
  have hprod : (f.roots.map fun r => X - C r).prod = f :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf.1 (admissible_roots_card hf)
  conv_lhs => rw [← hprod]
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  ext r
  simp

lemma admissible_abs_eval_eq_prod {f : Polynomial ℝ} (hf : Admissible f) (x : ℝ) :
    |f.eval x| = (f.roots.map fun r => |x - r|).prod := by
  rw [admissible_eval_eq_prod hf x]
  induction f.roots using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [abs_mul, ih]

lemma admissible_ne_root_of_escape {f : Polynomial ℝ}
    {x : ℝ} (hx : x ∈ escapeSet f) : ∀ r ∈ f.roots, x ≠ r := by
  intro r hr heq
  subst heq
  have hzero : f.eval x = 0 := Polynomial.isRoot_of_mem_roots hr
  have h1 : (1 : ℝ) ≤ |f.eval x| := hx
  rw [hzero, abs_zero] at h1
  linarith

lemma logPot_eq_log_abs_eval {f : Polynomial ℝ} (hf : Admissible f)
    {x : ℝ} (hne : ∀ r ∈ f.roots, x ≠ r) :
    logPot f x = Real.log |f.eval x| := by
  rw [logPot, admissible_abs_eval_eq_prod hf x]
  have hpos : ∀ r ∈ f.roots, |x - r| ≠ 0 := fun r hr => abs_ne_zero.mpr (sub_ne_zero.mpr (hne r hr))
  generalize hs : f.roots = s at hpos ⊢
  clear hs
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    have ha : |x - a| ≠ 0 := hpos a (Multiset.mem_cons_self a t)
    have ht : ∀ r ∈ t, |x - r| ≠ 0 := fun r hr => hpos r (Multiset.mem_cons_of_mem hr)
    have hprod_ne : (t.map fun r => |x - r|).prod ≠ 0 := by
      intro hz
      rw [Multiset.prod_eq_zero_iff] at hz
      rcases Multiset.mem_map.mp hz with ⟨r, hr, hzr⟩
      exact ht r hr hzr
    rw [Real.log_mul ha hprod_ne, ih ht]

lemma logPot_nonneg_of_escape {f : Polynomial ℝ} (hf : Admissible f)
    {x : ℝ} (hx : x ∈ escapeSet f) : 0 ≤ logPot f x := by
  rw [logPot_eq_log_abs_eval hf (admissible_ne_root_of_escape hx)]
  exact Real.log_nonneg hx

private lemma multiset_sum_nonpos {s : Multiset ℝ} (hs : ∀ y ∈ s, y ≤ 0) : s.sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.sum_cons]
    have ha : a ≤ 0 := hs a (Multiset.mem_cons_self a t)
    have ht : t.sum ≤ 0 := ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
    linarith

/-- Utility: if `Φ r < 0` for every root `r ∈ f.roots`, then `∑ r ∈ f.roots, Φ r < 0`. -/
lemma multiset_sum_lt_zero_of_admissible {f : Polynomial ℝ} (hf : Admissible f)
    {Φ : ℝ → ℝ} (hΦ : ∀ r ∈ f.roots, Φ r < 0) :
    (f.roots.map Φ).sum < 0 := by
  have hne : f.roots ≠ 0 := by
    intro h0
    have hdeg := admissible_natDegree_pos hf
    have hc := admissible_roots_card hf
    rw [h0, Multiset.card_zero] at hc
    omega
  obtain ⟨r0, hr0⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hr0
  rw [ht, Multiset.map_cons, Multiset.sum_cons]
  have hr0_lt : Φ r0 < 0 := hΦ r0 hr0
  have ht_le : (t.map Φ).sum ≤ 0 := multiset_sum_nonpos (fun y hy => by
    rcases Multiset.mem_map.mp hy with ⟨r, hr, rfl⟩
    exact le_of_lt (hΦ r (ht ▸ Multiset.mem_cons_of_mem hr)))
  linarith

/-! ### Lemma 1: No Two-Sided Interior Escape -/

/-- **Lemma 1 (No Two-Sided Interior Escape)**:
$E(f)$ cannot intersect both $(-1, 0)$ and $(0, 1)$. -/
theorem no_two_sided_escape {f : Polynomial ℝ} (hf : Admissible f)
    {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hEu : -u ∈ escapeSet f) (hEv : v ∈ escapeSet f) : False := by
  have huv : 0 < u + v := by linarith [hu.1, hv.1]
  let p : ℝ := v / (u + v)
  let q : ℝ := u / (u + v)
  have hp : 0 < p := div_pos hv.1 huv
  have hq : 0 < q := div_pos hu.1 huv
  have hsum_nonneg : 0 ≤ p * logPot f (-u) + q * logPot f v := by
    nlinarith [logPot_nonneg_of_escape hf hEu, logPot_nonneg_of_escape hf hEv]
  have hsum_eq : p * logPot f (-u) + q * logPot f v =
      (f.roots.map fun t => p * Real.log |t + u| + q * Real.log |t - v|).sum := by
    simp only [logPot]
    have h1 : ∀ t : ℝ, |-u - t| = |t + u| := fun t => by
      rw [← abs_neg]; congr 1; ring
    have h2 : ∀ t : ℝ, |v - t| = |t - v| := fun t => abs_sub_comm v t
    simp_rw [h1, h2]
    generalize f.roots = s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      linarith
  have hpt : ∀ t ∈ f.roots, p * Real.log |t + u| + q * Real.log |t - v| < 0 := by
    intro t ht
    have htI := admissible_roots_mem_Icc hf t ht
    have hne1 : t ≠ -u := (admissible_ne_root_of_escape hEu t ht).symm
    have hne2 : t ≠ v := (admissible_ne_root_of_escape hEv t ht).symm
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · -- Case 1: t ∈ [-1, -u)
      have h1 : |t + u| ≤ 1 - u := by
        rw [abs_of_neg (by linarith : t + u < 0)]; linarith [htI.1]
      have h2 : |t - v| ≤ 1 + v := by
        rw [abs_of_neg (by linarith : t - v < 0)]; linarith [htI.1]
      have hlog1 : Real.log |t + u| ≤ Real.log (1 - u) :=
        Real.log_le_log (abs_pos.mpr (by linarith)) h1
      have hlog2 : Real.log |t - v| ≤ Real.log (1 + v) :=
        Real.log_le_log (abs_pos.mpr (by linarith)) h2
      have hlt_a : Real.log (1 - u) < -u := by
        have := Real.log_lt_sub_one_of_pos (by linarith [hu.2] : 0 < 1 - u) (by linarith [hu.1])
        linarith
      have hlt_b : Real.log (1 + v) < v := by
        have := Real.log_lt_sub_one_of_pos (by linarith [hv.1] : 0 < 1 + v) (by linarith [hv.1])
        linarith
      have hpq : p * (-u) + q * v = 0 := by
        dsimp only [p, q]; field_simp; ring
      nlinarith
    · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
      · -- Case 2: t ∈ (-u, v)
        have htu : 0 < t + u := by linarith
        have hvt : 0 < v - t := by linarith
        rw [abs_of_pos htu, abs_of_neg (by linarith : t - v < 0)]
        have hneg : -(t - v) = v - t := by ring
        rw [hneg]
        have hdiv1 : Real.log (t + u) = Real.log ((t + u) / v) + Real.log v := by
          rw [Real.log_div (ne_of_gt htu) (ne_of_gt hv.1)]; ring
        have hdiv2 : Real.log (v - t) = Real.log ((v - t) / u) + Real.log u := by
          rw [Real.log_div (ne_of_gt hvt) (ne_of_gt hu.1)]; ring
        have hle1 : Real.log ((t + u) / v) ≤ (t + u) / v - 1 :=
          Real.log_le_sub_one_of_pos (div_pos htu hv.1)
        have hle2 : Real.log ((v - t) / u) ≤ (v - t) / u - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hvt hu.1)
        have hcomb : p * ((t + u) / v - 1) + q * ((v - t) / u - 1) = 0 := by
          dsimp only [p, q]
          have hv0 : v ≠ 0 := ne_of_gt hv.1
          have hu0 : u ≠ 0 := ne_of_gt hu.1
          have huv0 : u + v ≠ 0 := ne_of_gt huv
          field_simp
          ring
        have hlv : Real.log v < 0 := Real.log_neg hv.1 hv.2
        have hlu : Real.log u < 0 := Real.log_neg hu.1 hu.2
        rw [hdiv1, hdiv2]
        nlinarith
      · -- Case 3: t ∈ (v, 1]
        have h1 : |t + u| ≤ 1 + u := by
          rw [abs_of_pos (by linarith : 0 < t + u)]; linarith [htI.2]
        have h2 : |t - v| ≤ 1 - v := by
          rw [abs_of_pos (by linarith : 0 < t - v)]; linarith [htI.2]
        have hlog1 : Real.log |t + u| ≤ Real.log (1 + u) :=
          Real.log_le_log (abs_pos.mpr (by linarith)) h1
        have hlog2 : Real.log |t - v| ≤ Real.log (1 - v) :=
          Real.log_le_log (abs_pos.mpr (by linarith)) h2
        have hlt_a : Real.log (1 + u) < u := by
          have := Real.log_lt_sub_one_of_pos (by linarith [hu.1] : 0 < 1 + u) (by linarith [hu.1])
          linarith
        have hlt_b : Real.log (1 - v) < -v := by
          have := Real.log_lt_sub_one_of_pos (by linarith [hv.2] : 0 < 1 - v) (by linarith [hv.1])
          linarith
        have hpq : p * u + q * (-v) = 0 := by
          dsimp only [p, q]; field_simp; ring
        nlinarith
  have hlt : (f.roots.map fun t => p * Real.log |t + u| + q * Real.log |t - v|).sum < 0 :=
    multiset_sum_lt_zero_of_admissible hf hpt
  linarith

/-! ### Reflection Symmetry -/

/-- The reflected polynomial $g(x) = (-1)^{\deg f} f(-x)$. -/
noncomputable def reflectPoly (f : Polynomial ℝ) : Polynomial ℝ :=
  C ((-1 : ℝ) ^ f.natDegree) * f.comp (-X)

lemma reflectPoly_eval (f : Polynomial ℝ) (x : ℝ) :
    (reflectPoly f).eval x = (-1 : ℝ) ^ f.natDegree * f.eval (-x) := by
  simp [reflectPoly, Polynomial.eval_comp]

lemma abs_reflectPoly_eval (f : Polynomial ℝ) (x : ℝ) :
    |(reflectPoly f).eval x| = |f.eval (-x)| := by
  rw [reflectPoly_eval, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

lemma reflectPoly_admissible {f : Polynomial ℝ} (hf : Admissible f) :
    Admissible (reflectPoly f) := by
  have hprod : (f.roots.map fun r => X - C r).prod = f :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf.1 (admissible_roots_card hf)
  have hcard : f.roots.card = f.natDegree := admissible_roots_card hf
  have hgeq : reflectPoly f = ((f.roots.map Neg.neg).map fun r => X - C r).prod := by
    rw [reflectPoly, ← hcard]
    have hcomp : f.comp (-X) = (f.roots.map fun r => (X - C r).comp (-X)).prod := by
      conv_lhs => rw [← hprod]
      rw [Polynomial.multiset_prod_comp, Multiset.map_map]
      rfl
    rw [hcomp]
    generalize f.roots = s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
      rw [map_mul, Polynomial.C_neg, Polynomial.C_1]
      have hfac : (-1 : Polynomial ℝ) * ((X - C a).comp (-X)) = X - C (-a) := by
        simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
        ring
      calc C ((-1 : ℝ) ^ t.card) * (-1) * (((X - C a).comp (-X)) *
              (t.map (fun r => (X - C r).comp (-X))).prod)
          = ((-1) * (X - C a).comp (-X)) *
              (C ((-1 : ℝ) ^ t.card) * (t.map (fun r => (X - C r).comp (-X))).prod) := by ring
        _ = (X - C (-a)) * ((t.map Neg.neg).map fun r => X - C r).prod := by rw [hfac, ih]
  have hmonic : (reflectPoly f).Monic := by
    rw [hgeq]
    exact Polynomial.monic_multiset_prod_of_monic _ _ (fun p hp => by
      rcases Multiset.mem_map.mp hp with ⟨r, _, rfl⟩
      exact Polynomial.monic_X_sub_C _)
  have hdeg : (reflectPoly f).natDegree = f.natDegree := by
    rw [hgeq, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, hcard]
  have hne1 : reflectPoly f ≠ 1 := by
    intro h1
    have := admissible_natDegree_pos hf
    rw [h1, Polynomial.natDegree_one] at hdeg
    omega
  have hroots_eq : (reflectPoly f).roots = f.roots.map Neg.neg := by
    rw [hgeq, Polynomial.roots_multiset_prod_X_sub_C]
  have hfilt : ((reflectPoly f).roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card =
      (reflectPoly f).natDegree := by
    rw [hroots_eq, hdeg, ← hcard]
    have hall : ∀ r ∈ f.roots.map Neg.neg, r ∈ Set.Icc (-1 : ℝ) 1 := by
      intro r hr
      rcases Multiset.mem_map.mp hr with ⟨r0, hr0, rfl⟩
      have hI := admissible_roots_mem_Icc hf r0 hr0
      exact ⟨by linarith [hI.2], by linarith [hI.1]⟩
    rw [Multiset.filter_eq_self.mpr hall, Multiset.card_map]
  exact ⟨hmonic, hne1, hfilt⟩

lemma volume_sublevel_reflect (f : Polynomial ℝ) :
    volume (sublevelSet (reflectPoly f)) = volume (sublevelSet f) := by
  have hset : sublevelSet (reflectPoly f) = (fun x : ℝ => (-1 : ℝ) * x) ⁻¹' sublevelSet f := by
    ext x
    simp [sublevelSet, abs_reflectPoly_eval]
  rw [hset, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
  simp

lemma exists_canonical_reflection {f : Polynomial ℝ} (hf : Admissible f) :
    ∃ g : Polynomial ℝ, Admissible g ∧
      volume (sublevelSet g) = volume (sublevelSet f) ∧
      escapeSet g ∩ Set.Ioo (-1 : ℝ) 0 = ∅ := by
  by_cases h : escapeSet f ∩ Set.Ioo (-1 : ℝ) 0 = ∅
  · exact ⟨f, hf, rfl, h⟩
  · refine ⟨reflectPoly f, reflectPoly_admissible hf, volume_sublevel_reflect f, ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxE, hx1, hx2⟩
    have hnot : (escapeSet f ∩ Set.Ioo (-1 : ℝ) 0).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr h
    rcases hnot with ⟨y, hyE, hy1, hy2⟩
    have hnegxE : -x ∈ escapeSet f := by
      simpa [escapeSet, abs_reflectPoly_eval] using hxE
    have hnegyE : -(-y) ∈ escapeSet f := by simpa using hyE
    exact no_two_sided_escape hf
      (u := -y) (v := -x) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hnegyE hnegxE

/-! ### Strict Exterior Monotonicity & Canonical Parameters $(a, b, R, s_{\mathrm{in}})$ -/

lemma abs_eval_strictAnti_left {f : Polynomial ℝ} (hf : Admissible f)
    {x y : ℝ} (hxy : x < y) (hy : y ≤ -1) : |f.eval y| < |f.eval x| := by
  rw [admissible_abs_eval_eq_prod hf x, admissible_abs_eval_eq_prod hf y]
  have hne : f.roots ≠ 0 := by
    intro h0
    have := admissible_natDegree_pos hf
    have := admissible_roots_card hf
    rw [h0, Multiset.card_zero] at this
    omega
  have hroots := admissible_roots_mem_Icc hf
  generalize hs : f.roots = s at hne hroots ⊢
  clear hs
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons r t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hr := hroots r (Multiset.mem_cons_self r t)
    have hlt_r : |y - r| < |x - r| := by
      rw [abs_of_nonpos (by linarith [hr.1]), abs_of_neg (by linarith [hr.1])]
      linarith
    by_cases ht0 : t = 0
    · subst ht0; simpa using hlt_r
    · have ht_lt := ih ht0 (fun q hq => hroots q (Multiset.mem_cons_of_mem hq))
      have ht_nn : 0 ≤ (t.map fun q => |y - q|).prod :=
        Multiset.prod_nonneg (fun z hz => by
          rcases Multiset.mem_map.mp hz with ⟨q, _, rfl⟩; exact abs_nonneg _)
      have hpos_x : 0 < |x - r| := by linarith [abs_nonneg (y - r)]
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (le_of_lt hlt_r) ht_lt ht_nn hpos_x

lemma abs_eval_strictMono_right {f : Polynomial ℝ} (hf : Admissible f)
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) : |f.eval x| < |f.eval y| := by
  rw [admissible_abs_eval_eq_prod hf x, admissible_abs_eval_eq_prod hf y]
  have hne : f.roots ≠ 0 := by
    intro h0
    have := admissible_natDegree_pos hf
    have := admissible_roots_card hf
    rw [h0, Multiset.card_zero] at this
    omega
  have hroots := admissible_roots_mem_Icc hf
  generalize hs : f.roots = s at hne hroots ⊢
  clear hs
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons r t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hr := hroots r (Multiset.mem_cons_self r t)
    have hlt_r : |x - r| < |y - r| := by
      rw [abs_of_nonneg (by linarith [hr.2]), abs_of_pos (by linarith [hr.2])]
      linarith
    by_cases ht0 : t = 0
    · subst ht0; simpa using hlt_r
    · have ht_lt := ih ht0 (fun q hq => hroots q (Multiset.mem_cons_of_mem hq))
      have ht_nn : 0 ≤ (t.map fun q => |x - q|).prod :=
        Multiset.prod_nonneg (fun z hz => by
          rcases Multiset.mem_map.mp hz with ⟨q, _, rfl⟩; exact abs_nonneg _)
      have hpos_y : 0 < |y - r| := by linarith [abs_nonneg (x - r)]
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (le_of_lt hlt_r) ht_lt ht_nn hpos_y

private lemma one_le_multiset_prod {s : Multiset ℝ} (hs : ∀ z ∈ s, 1 ≤ z) : 1 ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hs a (Multiset.mem_cons_self a t))
      (ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz)))

lemma abs_eval_ge_one_at_neg_two {f : Polynomial ℝ} (hf : Admissible f) :
    1 ≤ |f.eval (-2)| := by
  rw [admissible_abs_eval_eq_prod hf (-2)]
  exact one_le_multiset_prod (fun z hz => by
    rcases Multiset.mem_map.mp hz with ⟨r, hr, rfl⟩
    have hI := admissible_roots_mem_Icc hf r hr
    rw [abs_of_neg (by linarith [hI.1])]
    linarith [hI.1])

lemma abs_eval_ge_one_at_two {f : Polynomial ℝ} (hf : Admissible f) :
    1 ≤ |f.eval 2| := by
  rw [admissible_abs_eval_eq_prod hf 2]
  exact one_le_multiset_prod (fun z hz => by
    rcases Multiset.mem_map.mp hz with ⟨r, hr, rfl⟩
    have hI := admissible_roots_mem_Icc hf r hr
    rw [abs_of_pos (by linarith [hI.2])]
    linarith [hI.2])

/-- Canonical decomposition data for an admissible polynomial with `E ∩ (-1, 0) = ∅` and `|S| < 2`. -/
structure CanonicalData (f : Polynomial ℝ) where
  a : ℝ
  b : ℝ
  R : ℝ
  s_in : ℝ
  ha : 1 ≤ a
  hb0 : 0 ≤ b
  hb1 : b < 1
  hR : 0 ≤ R
  hs : 0 ≤ s_in
  haE : -a ∈ escapeSet f
  hbE : b ∈ escapeSet f
  hRE : 1 + R ∈ escapeSet f
  hvol : ENNReal.ofReal (a + b + R + s_in) ≤ volume (sublevelSet f)
  /-- Strictly increasing partition nodes `b = z_0 < z_1 < ... < z_M = 1 + R`, all in `E(f)`. -/
  zs : List ℝ
  hzs_ne : zs ≠ []
  hzs_head : zs.head hzs_ne = b
  hzs_last : zs.getLast hzs_ne = 1 + R
  hzs_sorted : zs.Pairwise (· < ·)
  hzs_E : ∀ z ∈ zs, z ∈ escapeSet f
  /-- Every consecutive interval `(u, v)` is wholly in `E` or wholly in `S`;
      if wholly in `S` and `u < 1`, then `min v 1 - u ≤ s_in`. -/
  hzs_step : ∀ (u v : ℝ), (u, v) ∈ zs.zip zs.tail →
    (∀ x ∈ Set.Icc u v, x ∈ escapeSet f) ∨
    (Set.Ioo u v ⊆ sublevelSet f ∧ (u < 1 → min v 1 - u ≤ s_in))

private lemma exists_left_escape {f : Polynomial ℝ} (hf : Admissible f)
    (hno : escapeSet f ∩ Set.Ioo (-1 : ℝ) 0 = ∅) :
    ∃ a : ℝ, 1 ≤ a ∧ -a ∈ escapeSet f ∧ Set.Ioo (-a) 0 ⊆ sublevelSet f := by
  have hIoo_sub : Set.Ioo (-1 : ℝ) 0 ⊆ sublevelSet f := by
    intro x hx
    by_contra h
    simp only [sublevelSet, Set.mem_ofPred_eq, not_lt] at h
    have hxE : x ∈ escapeSet f := h
    have : x ∈ escapeSet f ∩ Set.Ioo (-1 : ℝ) 0 := ⟨hxE, hx⟩
    rw [hno] at this
    exact this
  by_cases h1 : 1 ≤ |f.eval (-1)|
  · exact ⟨1, le_refl 1, h1, hIoo_sub⟩
  · have hlt1 : |f.eval (-1)| < 1 := not_le.mp h1
    have hcont : ContinuousOn (fun x => |f.eval x|) (Set.Icc (-2 : ℝ) (-1)) :=
      f.continuous.abs.continuousOn
    have hmem : (1 : ℝ) ∈ Set.Icc |f.eval (-1)| |f.eval (-2)| :=
      ⟨le_of_lt hlt1, abs_eval_ge_one_at_neg_two hf⟩
    obtain ⟨x0, hx0I, hx0eq⟩ := intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ -1) hcont hmem
    refine ⟨-x0, by linarith [hx0I.2], ?_, ?_⟩
    · show 1 ≤ |f.eval (- -x0)|
      dsimp only at hx0eq
      rw [neg_neg, hx0eq]
    · intro x hx
      rw [neg_neg] at hx
      rcases lt_or_ge x (-1) with hlt | hge
      · have hxlt : |f.eval x| < |f.eval x0| :=
          abs_eval_strictAnti_left hf hx.1 (le_of_lt hlt)
        simpa [sublevelSet, hx0eq] using hxlt
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · exact hlt1
        · exact hIoo_sub ⟨hgt, hx.2⟩

private lemma exists_right_escape {f : Polynomial ℝ} (hf : Admissible f) :
    ∃ R : ℝ, 0 ≤ R ∧ 1 + R ∈ escapeSet f ∧ Set.Ioo 1 (1 + R) ⊆ sublevelSet f := by
  by_cases h1 : 1 ≤ |f.eval 1|
  · refine ⟨0, le_refl 0, ?_, ?_⟩
    · show 1 ≤ |f.eval (1 + 0)|
      simpa using h1
    · intro x hx; linarith [hx.1, hx.2]
  · have hlt1 : |f.eval 1| < 1 := not_le.mp h1
    have hcont : ContinuousOn (fun x => |f.eval x|) (Set.Icc (1 : ℝ) 2) :=
      f.continuous.abs.continuousOn
    have hmem : (1 : ℝ) ∈ Set.Icc |f.eval 1| |f.eval 2| :=
      ⟨le_of_lt hlt1, abs_eval_ge_one_at_two hf⟩
    obtain ⟨x0, hx0I, hx0eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont hmem
    refine ⟨x0 - 1, by linarith [hx0I.1], ?_, ?_⟩
    · show 1 ≤ |f.eval (1 + (x0 - 1))|
      have : 1 + (x0 - 1) = x0 := by ring
      dsimp only at hx0eq
      rw [this, hx0eq]
    · intro x hx
      have hxeq : 1 + (x0 - 1) = x0 := by ring
      rw [hxeq] at hx
      have hxlt : |f.eval x| < |f.eval x0| := abs_eval_strictMono_right hf (le_of_lt hx.1) hx.2
      simpa [sublevelSet, hx0eq] using hxlt

private lemma f_sq_sub_one_ne_zero {f : Polynomial ℝ} (hf : Admissible f) :
    f ^ 2 - 1 ≠ 0 := by
  intro h0
  have hsq : f ^ 2 = 1 := sub_eq_zero.mp h0
  have hdeg : (f ^ 2).natDegree = 2 * f.natDegree := by
    rw [hf.1.natDegree_pow]
  rw [hsq, Polynomial.natDegree_one] at hdeg
  have := admissible_natDegree_pos hf
  omega

private lemma mem_zip_tail_no_between {zs : List ℝ} (hsort : zs.Pairwise (· < ·))
    {u v : ℝ} (huv : (u, v) ∈ zs.zip zs.tail) :
    u < v ∧ ∀ z ∈ zs, ¬ (u < z ∧ z < v) := by
  induction zs with
  | nil => simp at huv
  | cons a tl ih =>
    cases tl with
    | nil => simp at huv
    | cons b rest =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at huv
      rcases List.pairwise_cons.mp hsort with ⟨ha_lt, htl_sort⟩
      rcases huv with hEq | hmem
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        refine ⟨ha_lt v (List.mem_cons_self ..), ?_⟩
        intro z hz ⟨huz, hzv⟩
        rcases List.mem_cons.mp hz with hza | hz'
        · linarith
        · rcases List.mem_cons.mp hz' with hzb | hz''
          · linarith
          · have hlt : v < z := (List.pairwise_cons.mp htl_sort).1 z hz''
            linarith
      · obtain ⟨huv_lt, hno⟩ := ih htl_sort hmem
        refine ⟨huv_lt, ?_⟩
        intro z hz hbet
        rcases List.mem_cons.mp hz with hza | hz'
        · have hu_mem : u ∈ b :: rest := (List.of_mem_zip hmem).1
          have hau : a < u := ha_lt u hu_mem
          linarith [hbet.1, hza]
        · exact hno z hz' hbet

private lemma mem_zip_tail_mem_left_right {zs : List ℝ} {u v : ℝ}
    (huv : (u, v) ∈ zs.zip zs.tail) : u ∈ zs ∧ v ∈ zs := by
  have h := List.of_mem_zip huv
  exact ⟨h.1, List.mem_of_mem_tail h.2⟩

private lemma pairwise_lt_of_pairwise_le_nodup {l : List ℝ}
    (hle : l.Pairwise (· ≤ ·)) (hnd : l.Nodup) : l.Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnd
    exact ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) (fun h => hnd.1 (h ▸ hb)), ih hle.2 hnd.2⟩

/-- **Lemma 2 (Canonical Decomposition)**:
Assuming $E(f) \cap (-1, 0) = \emptyset$ and $|S(f)| < 2$, constructs canonical parameters
$(a, b, R, s_{\mathrm{in}})$ and a finite partition of $[b, 1 + R]$ with endpoints in $E(f)$. -/
theorem canonical_decomp {f : Polynomial ℝ} (hf : Admissible f)
    (hno : escapeSet f ∩ Set.Ioo (-1 : ℝ) 0 = ∅)
    (hvol_lt : volume (sublevelSet f) < 2) :
    Nonempty (CanonicalData f) := by
  obtain ⟨a, ha1, haE, hIoo_left⟩ := exists_left_escape hf hno
  obtain ⟨R, hR0, hRE, hIoo_right⟩ := exists_right_escape hf
  let Epos : Set ℝ := escapeSet f ∩ Set.Ici 0
  have hEpos_closed : IsClosed Epos :=
    (isClosed_le continuous_const f.continuous.abs).inter isClosed_Ici
  have hEpos_ne : Epos.Nonempty := ⟨1 + R, hRE, show (0 : ℝ) ≤ 1 + R by linarith⟩
  have hEpos_bdd : BddBelow Epos := ⟨0, fun x hx => hx.2⟩
  let b : ℝ := sInf Epos
  have hb_mem : b ∈ Epos := hEpos_closed.csInf_mem hEpos_ne hEpos_bdd
  have hbE : b ∈ escapeSet f := hb_mem.1
  have hb0 : 0 ≤ b := hb_mem.2
  have hb_le_1R : b ≤ 1 + R := csInf_le hEpos_bdd ⟨hRE, show (0 : ℝ) ≤ 1 + R by linarith⟩
  have hIoo_mid : Set.Ioo 0 b ⊆ sublevelSet f := by
    intro x hx
    by_contra hnot
    simp only [sublevelSet, Set.mem_ofPred_eq, not_lt] at hnot
    have hxE : x ∈ Epos := ⟨hnot, le_of_lt hx.1⟩
    have : b ≤ x := csInf_le hEpos_bdd hxE
    linarith [hx.2]
  have hb1 : b < 1 := by
    by_contra hge
    have hbge1 : 1 ≤ b := not_lt.mp hge
    have hsub : Set.Ioo (-a) 0 ∪ Set.Ioo 0 1 ⊆ sublevelSet f := by
      intro x hx
      rcases hx with h1 | h2
      · exact hIoo_left h1
      · exact hIoo_mid ⟨h2.1, lt_of_lt_of_le h2.2 hbge1⟩
    have hdisj : Disjoint (Set.Ioo (-a) 0) (Set.Ioo (0 : ℝ) 1) :=
      Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
    have hmeas : (2 : ℝ≥0∞) ≤ volume (sublevelSet f) := by
      calc (2 : ℝ≥0∞) = ENNReal.ofReal (1 + 1) := by norm_num
        _ ≤ ENNReal.ofReal (a + 1) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal a + ENNReal.ofReal 1 :=
          ENNReal.ofReal_add (by linarith) zero_le_one
        _ = volume (Set.Ioo (-a) 0) + volume (Set.Ioo (0 : ℝ) 1) := by
          rw [Real.volume_Ioo, Real.volume_Ioo]; norm_num
        _ = volume (Set.Ioo (-a) 0 ∪ Set.Ioo (0 : ℝ) 1) :=
          (measure_union hdisj measurableSet_Ioo).symm
        _ ≤ volume (sublevelSet f) := measure_mono hsub
    exact not_lt_of_ge hmeas hvol_lt
  let Sin : Set ℝ := sublevelSet f ∩ Set.Ioo b 1
  have hSin_meas : MeasurableSet Sin :=
    (isOpen_lt f.continuous.abs continuous_const).measurableSet.inter measurableSet_Ioo
  have hSin_fin : volume Sin ≠ ⊤ := by
    have hle : volume Sin ≤ volume (Set.Ioo b 1) := measure_mono Set.inter_subset_right
    rw [Real.volume_Ioo] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  let s_in : ℝ := (volume Sin).toReal
  have hs0 : 0 ≤ s_in := ENNReal.toReal_nonneg
  have hSin_eq : ENNReal.ofReal s_in = volume Sin := ENNReal.ofReal_toReal hSin_fin
  have hvol : ENNReal.ofReal (a + b + R + s_in) ≤ volume (sublevelSet f) := by
    let A1 := Set.Ioo (-a) 0
    let A2 := Set.Ioo 0 b
    let A3 := Sin
    let A4 := Set.Ioo 1 (1 + R)
    have hsub : ((A1 ∪ A2) ∪ A3) ∪ A4 ⊆ sublevelSet f := by
      intro x hx
      rcases hx with ((h1 | h2) | h3) | h4
      · exact hIoo_left h1
      · exact hIoo_mid h2
      · exact h3.1
      · exact hIoo_right h4
    have hd12 : Disjoint A1 A2 :=
      Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
    have hd12_3 : Disjoint (A1 ∪ A2) A3 :=
      Set.disjoint_left.mpr fun x h12 h3 => by
        rcases h12 with h1 | h2
        · linarith [h1.2, hb0, h3.2.1]
        · linarith [h2.2, h3.2.1]
    have hd123_4 : Disjoint ((A1 ∪ A2) ∪ A3) A4 :=
      Set.disjoint_left.mpr fun x h123 h4 => by
        rcases h123 with (h1 | h2) | h3
        · linarith [h1.2, h4.1]
        · linarith [h2.2, hb1, h4.1]
        · linarith [h3.2.2, h4.1]
    have hvol_union :
        volume (((A1 ∪ A2) ∪ A3) ∪ A4) =
          volume A1 + volume A2 + volume A3 + volume A4 := by
      rw [measure_union hd123_4 measurableSet_Ioo,
          measure_union hd12_3 hSin_meas,
          measure_union hd12 measurableSet_Ioo]
    have hvolA1 : volume A1 = ENNReal.ofReal a := by
      simp only [A1, Real.volume_Ioo]; congr 1; ring
    have hvolA2 : volume A2 = ENNReal.ofReal b := by
      simp only [A2, Real.volume_Ioo]; congr 1; ring
    have hvolA4 : volume A4 = ENNReal.ofReal R := by
      simp only [A4, Real.volume_Ioo]; congr 1; ring
    calc ENNReal.ofReal (a + b + R + s_in)
        = ENNReal.ofReal (a + b + s_in + R) := by congr 1; ring
      _ = ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal s_in + ENNReal.ofReal R := by
          rw [ENNReal.ofReal_add (by linarith) hR0,
              ENNReal.ofReal_add (by linarith) hs0,
              ENNReal.ofReal_add (by linarith) hb0]
      _ = volume A1 + volume A2 + volume A3 + volume A4 := by
          rw [hvolA1, hvolA2, hSin_eq, hvolA4]
      _ = volume (((A1 ∪ A2) ∪ A3) ∪ A4) := hvol_union.symm
      _ ≤ volume (sublevelSet f) := measure_mono hsub
  classical
  let Zfin : Finset ℝ :=
    ((f ^ 2 - 1).roots.toFinset.filter (fun x => b ≤ x ∧ x ≤ 1 + R)) ∪ {b, 1 + R}
  let zs : List ℝ := Zfin.sort (· ≤ ·)
  have hmem_zs : ∀ x, x ∈ zs ↔ x ∈ Zfin := fun x => Finset.mem_sort (· ≤ ·)
  have hzs_E : ∀ z ∈ zs, z ∈ escapeSet f := by
    intro z hz
    rw [hmem_zs] at hz
    rcases Finset.mem_union.mp hz with hroot | hend
    · have hrt : z ∈ (f ^ 2 - 1).roots := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hroot).1
      have hev : (f ^ 2 - 1).eval z = 0 := Polynomial.isRoot_of_mem_roots hrt
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one] at hev
      have hsq : (f.eval z) ^ 2 = 1 := sub_eq_zero.mp hev
      have habs : |f.eval z| = 1 := by
        have := sq_eq_one_iff.mp hsq
        rcases this with h | h <;> simp [h]
      exact le_of_eq habs.symm
    · rcases Finset.mem_insert.mp hend with rfl | hend2
      · exact hbE
      · rw [Finset.mem_singleton.mp hend2]; exact hRE
  have hzs_Icc : ∀ z ∈ zs, b ≤ z ∧ z ≤ 1 + R := by
    intro z hz
    rw [hmem_zs] at hz
    rcases Finset.mem_union.mp hz with hroot | hend
    · exact (Finset.mem_filter.mp hroot).2
    · rcases Finset.mem_insert.mp hend with rfl | hend2
      · exact ⟨le_refl b, hb_le_1R⟩
      · rw [Finset.mem_singleton.mp hend2]; exact ⟨hb_le_1R, le_refl _⟩
  have hb_in_zs : b ∈ zs := (hmem_zs b).mpr (Finset.mem_union_right _ (Finset.mem_insert_self ..))
  have hR_in_zs : 1 + R ∈ zs :=
    (hmem_zs (1 + R)).mpr (Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hzs_ne : zs ≠ [] := List.ne_nil_of_mem hb_in_zs
  have hzs_sorted : zs.Pairwise (· < ·) :=
    pairwise_lt_of_pairwise_le_nodup (Zfin.pairwise_sort (· ≤ ·)) (Zfin.sort_nodup (· ≤ ·))
  have hzs_head : zs.head hzs_ne = b := by
    have hhead_mem : zs.head hzs_ne ∈ zs := List.head_mem hzs_ne
    have hle1 : b ≤ zs.head hzs_ne := (hzs_Icc _ hhead_mem).1
    have hle2 : zs.head hzs_ne ≤ b := by
      have : ∀ (l : List ℝ) (hne : l ≠ []), l.Pairwise (· < ·) → ∀ x ∈ l, l.head hne ≤ x := by
        intro l hne hp x hx
        cases l with
        | nil => exact absurd rfl hne
        | cons hd tl =>
          simp only [List.head_cons]
          rcases List.mem_cons.mp hx with rfl | htl
          · exact le_refl _
          · exact le_of_lt ((List.pairwise_cons.mp hp).1 x htl)
      exact this zs hzs_ne hzs_sorted b hb_in_zs
    exact le_antisymm hle2 hle1
  have hzs_last : zs.getLast hzs_ne = 1 + R := by
    have hlast_mem : zs.getLast hzs_ne ∈ zs := List.getLast_mem hzs_ne
    have hle1 : zs.getLast hzs_ne ≤ 1 + R := (hzs_Icc _ hlast_mem).2
    have hle2 : 1 + R ≤ zs.getLast hzs_ne := by
      have hpair_le : zs.Pairwise (· ≤ ·) := hzs_sorted.imp le_of_lt
      have : ∀ (l : List ℝ) (hne : l ≠ []), l.Pairwise (· ≤ ·) → ∀ x ∈ l, x ≤ l.getLast hne := by
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons hd tl ih =>
          intro _ hp x hx
          cases tl with
          | nil =>
            simp only [List.mem_singleton] at hx
            subst hx; simp
          | cons hd2 rest =>
            simp only [List.getLast_cons (List.cons_ne_nil hd2 rest)]
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact (List.pairwise_cons.mp hp).1 _ (List.getLast_mem (List.cons_ne_nil hd2 rest))
            · exact ih (List.cons_ne_nil hd2 rest) (List.pairwise_cons.mp hp).2 x hx'
      exact this zs hzs_ne hpair_le (1 + R) hR_in_zs
    exact le_antisymm hle1 hle2
  have hzs_step : ∀ (u v : ℝ), (u, v) ∈ zs.zip zs.tail →
      (∀ x ∈ Set.Icc u v, x ∈ escapeSet f) ∨
      (Set.Ioo u v ⊆ sublevelSet f ∧ (u < 1 → min v 1 - u ≤ s_in)) := by
    intro u v huv
    obtain ⟨huv_lt, hno_between⟩ := mem_zip_tail_no_between hzs_sorted huv
    obtain ⟨hu_zs, hv_zs⟩ := mem_zip_tail_mem_left_right huv
    have hu_Icc := hzs_Icc u hu_zs
    have hv_Icc := hzs_Icc v hv_zs
    have hne_one : ∀ x ∈ Set.Ioo u v, |f.eval x| ≠ 1 := by
      intro x hx heq
      have hsq : (f.eval x) ^ 2 = 1 := by
        rw [← sq_abs, heq]; norm_num
      have hrt : x ∈ (f ^ 2 - 1).roots := by
        rw [Polynomial.mem_roots (f_sq_sub_one_ne_zero hf), Polynomial.IsRoot.def]
        simp [hsq]
      have hx_in : x ∈ zs := by
        rw [hmem_zs]
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr hrt, by linarith [hu_Icc.1, hx.1], by linarith [hv_Icc.2, hx.2]⟩)
      exact hno_between x hx_in ⟨hx.1, hx.2⟩
    let mid : ℝ := (u + v) / 2
    have hmid_in : mid ∈ Set.Ioo u v := ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
    by_cases hmid : 1 ≤ |f.eval mid|
    · left
      intro x hx
      rcases eq_or_lt_of_le hx.1 with hxEq | hx1
      · rw [← hxEq]; exact hzs_E u hu_zs
      rcases eq_or_lt_of_le hx.2 with hxEq | hx2
      · rw [hxEq]; exact hzs_E v hv_zs
      by_contra hlt
      simp only [escapeSet, Set.mem_ofPred_eq, not_le] at hlt
      have hmid_gt : 1 < |f.eval mid| :=
        lt_of_le_of_ne hmid (hne_one mid hmid_in).symm
      rcases le_total x mid with hxm | hmx
      · have hcont : ContinuousOn (fun t => |f.eval t|) (Set.Icc x mid) :=
          f.continuous.abs.continuousOn
        obtain ⟨c, hcI, hceq⟩ :=
          intermediate_value_Icc hxm hcont ⟨le_of_lt hlt, le_of_lt hmid_gt⟩
        exact hne_one c ⟨by linarith [hcI.1], by linarith [hcI.2, hmid_in.2]⟩ hceq
      · have hcont : ContinuousOn (fun t => |f.eval t|) (Set.Icc mid x) :=
          f.continuous.abs.continuousOn
        obtain ⟨c, hcI, hceq⟩ :=
          intermediate_value_Icc' hmx hcont ⟨le_of_lt hlt, le_of_lt hmid_gt⟩
        exact hne_one c ⟨by linarith [hcI.1, hmid_in.1], by linarith [hcI.2]⟩ hceq
    · right
      have hmid_lt : |f.eval mid| < 1 := not_le.mp hmid
      have hIoo_S : Set.Ioo u v ⊆ sublevelSet f := by
        intro x hx
        by_contra hnot
        simp only [sublevelSet, Set.mem_ofPred_eq, not_lt] at hnot
        have hxgt : 1 < |f.eval x| := lt_of_le_of_ne hnot (hne_one x hx).symm
        rcases le_total x mid with hxm | hmx
        · have hcont : ContinuousOn (fun t => |f.eval t|) (Set.Icc x mid) :=
            f.continuous.abs.continuousOn
          obtain ⟨c, hcI, hceq⟩ :=
            intermediate_value_Icc' hxm hcont ⟨le_of_lt hmid_lt, le_of_lt hxgt⟩
          exact hne_one c ⟨by linarith [hcI.1, hx.1], by linarith [hcI.2, hmid_in.2]⟩ hceq
        · have hcont : ContinuousOn (fun t => |f.eval t|) (Set.Icc mid x) :=
            f.continuous.abs.continuousOn
          obtain ⟨c, hcI, hceq⟩ :=
            intermediate_value_Icc hmx hcont ⟨le_of_lt hmid_lt, le_of_lt hxgt⟩
          exact hne_one c ⟨by linarith [hcI.1, hmid_in.1], by linarith [hcI.2, hx.2]⟩ hceq
      refine ⟨hIoo_S, ?_⟩
      intro hu1
      have hsub_Sin : Set.Ioo u (min v 1) ⊆ Sin := by
        intro x hx
        refine ⟨hIoo_S ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_left v 1)⟩, ?_, ?_⟩
        · linarith [hu_Icc.1, hx.1]
        · exact lt_of_lt_of_le hx.2 (min_le_right v 1)
      have hmeas_le : volume (Set.Ioo u (min v 1)) ≤ volume Sin := measure_mono hsub_Sin
      rw [Real.volume_Ioo, ← hSin_eq] at hmeas_le
      exact (ENNReal.ofReal_le_ofReal_iff hs0).mp hmeas_le
  exact ⟨⟨a, b, R, s_in, ha1, hb0, hb1, hR0, hs0, haE, hbE, hRE, hvol,
    zs, hzs_ne, hzs_head, hzs_last, hzs_sorted, hzs_E, hzs_step⟩⟩

end Erdos1038.Canonical
