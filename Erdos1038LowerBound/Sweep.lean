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
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Disjoint-Hole Endpoint-Sweep Lemma and Block Integral Bounds (Lemma 3)

Defines the exact logarithmic kernel integral
$$I(u, v; t) = \int_u^v \log |x - t|\,dx = F_t(v) - F_t(u), \qquad
  F_t(x) = (x - t)\log|x - t| - (x - t),$$
proves its concavity outside $[u, v]$ and convexity on $[u, v]$, proves the exact sweep
constant bound
$$H(r) := \int_0^1 \log\frac{s + r}{|s - r|}\,ds \le 2\log(1 + \sqrt{2}) < 2\log(5/2) < 2,$$
and establishes **Lemma 3 (`sweep_contradiction`)**: for any canonical polynomial
decomposition and any nondecreasing piecewise-constant density $\rho$ on $[c_0, 1]$ with
$c_0 \ge b$, sweeping $\rho(x)\,dx$ on each sublevel hole $(u_j, v_j)$ linearly to its
escape endpoints $\{u_j, v_j\} \subseteq E(f)$ produces a nonnegative potential functional
bounded above root-by-root by the swept kernel plus the penalty
$2 \cdot \mathbf{1}_{t > b} \cdot \rho_{\sup}(\min(1, t + s_{\mathrm{in}})) \cdot s_{\mathrm{in}}$.
-/

@[expose] public section

open scoped Real
open MeasureTheory Set Polynomial Erdos1038.Canonical

namespace Erdos1038.Sweep

/-! ### List Summation Utilities -/

private lemma list_sum_add {α : Type} (l : List α) (f1 f2 : α → ℝ) :
    (l.map fun x => f1 x + f2 x).sum = (l.map f1).sum + (l.map f2).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_swap_sum {α β : Type} (l1 : List α) (l2 : List β) (F : α → β → ℝ) :
    (l1.map fun x => (l2.map fun y => F x y).sum).sum =
      (l2.map fun y => (l1.map fun x => F x y).sum).sum := by
  induction l1 with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← list_sum_add]

private lemma list_mul_sum {α : Type} (l : List α) (c : ℝ) (F : α → ℝ) :
    c * (l.map F).sum = (l.map fun x => c * F x).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

private lemma list_sum_le {α : Type} (l : List α) (f1 f2 : α → ℝ)
    (h : ∀ x ∈ l, f1 x ≤ f2 x) : (l.map f1).sum ≤ (l.map f2).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    linarith

private lemma list_sum_nonpos {l : List ℝ} (h : ∀ y ∈ l, y ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have htl := ih (fun y hy => h y (List.mem_cons_of_mem a hy))
    linarith

private lemma list_multiset_swap {α : Type} (l : List α) (s : Multiset ℝ) (F : α → ℝ → ℝ) :
    (l.map fun x => (s.map (F x)).sum).sum = (s.map fun t => (l.map fun x => F x t).sum).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r t iht => simp only [Multiset.map_cons, Multiset.sum_cons]; linarith

/-! ### Logarithmic Integral `Ival` and Elementary Identities -/

/-- Auxiliary function $g(d) = d \log d - d$ (with $g(0) = 0$ since `Real.log 0 = 0`). -/
noncomputable def g (d : ℝ) : ℝ := d * Real.log d - d

/-- Antiderivative $F_t(x) = (x - t)\log|x - t| - (x - t)$. -/
noncomputable def F_log (t x : ℝ) : ℝ := (x - t) * Real.log |x - t| - (x - t)

/-- Exact logarithmic block integral $I(u, v; t) = \int_u^v \log |x - t|\,dx$. -/
noncomputable def Ival (u v t : ℝ) : ℝ := F_log t v - F_log t u

lemma g_zero : g 0 = 0 := by simp [g]

lemma intervalIntegrable_log_abs_sub (u v t : ℝ) :
    IntervalIntegrable (fun x => Real.log |x - t|) volume u v := by
  simp_rw [Real.log_abs]
  have h := (intervalIntegral.intervalIntegrable_log' (a := u - t) (b := v - t)).comp_sub_right t
  simpa using h

lemma integral_log_abs_sub (u v t : ℝ) :
    ∫ x in u..v, Real.log |x - t| = Ival u v t := by
  simp_rw [Real.log_abs]
  rw [intervalIntegral.integral_comp_sub_right Real.log t, integral_log]
  simp only [Ival, F_log, Real.log_abs]
  ring

lemma Ival_self (u t : ℝ) : Ival u u t = 0 := by simp [Ival]

lemma Ival_eq_left {u v t : ℝ} (htu : t ≤ u) (huv : u ≤ v) :
    Ival u v t = g (v - t) - g (u - t) := by
  have h1 : 0 ≤ u - t := by linarith
  have h2 : 0 ≤ v - t := by linarith
  simp only [Ival, F_log, g, abs_of_nonneg h1, abs_of_nonneg h2]

lemma Ival_eq_right {u v t : ℝ} (huv : u ≤ v) (hvt : v ≤ t) :
    Ival u v t = g (t - u) - g (t - v) := by
  have h1 : 0 ≤ t - u := by linarith
  have h2 : 0 ≤ t - v := by linarith
  have ha1 : |u - t| = t - u := by rw [abs_sub_comm, abs_of_nonneg h1]
  have ha2 : |v - t| = t - v := by rw [abs_sub_comm, abs_of_nonneg h2]
  simp only [Ival, F_log, g, ha1, ha2]
  ring

lemma Ival_eq_mid {u v t : ℝ} (hut : u ≤ t) (htv : t ≤ v) :
    Ival u v t = g (t - u) + g (v - t) := by
  have h1 : 0 ≤ t - u := by linarith
  have h2 : 0 ≤ v - t := by linarith
  have ha1 : |u - t| = t - u := by rw [abs_sub_comm, abs_of_nonneg h1]
  have ha2 : |v - t| = v - t := abs_of_nonneg h2
  simp only [Ival, F_log, g, ha1, ha2]
  ring

/-! ### Concavity Outside `[u, v]` and Convexity Inside `[u, v]` -/

lemma continuous_g : Continuous g := by
  unfold g
  exact Real.continuous_mul_log.sub continuous_id

lemma hasDerivAt_g {d : ℝ} (hd : 0 < d) : HasDerivAt g (Real.log d) d := by
  unfold g
  have h1 : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log d + d * d⁻¹) d :=
    (hasDerivAt_id' d).fun_mul (Real.hasDerivAt_log (ne_of_gt hd))
  have h2 : HasDerivAt (fun x : ℝ => x * Real.log x - x) (1 * Real.log d + d * d⁻¹ - 1) d :=
    h1.fun_sub (hasDerivAt_id' d)
  have hsimp : 1 * Real.log d + d * d⁻¹ - 1 = Real.log d := by
    rw [mul_inv_cancel₀ (ne_of_gt hd)]; ring
  rwa [hsimp] at h2

lemma continuous_Ival (u v : ℝ) : Continuous (fun t => Ival u v t) := by
  unfold Ival F_log
  have h1 : Continuous (fun t : ℝ => (v - t) * Real.log |v - t| - (v - t)) := by
    have hlog : Continuous (fun t : ℝ => (v - t) * Real.log (v - t)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    simp_rw [Real.log_abs]
    exact hlog.sub (continuous_const.sub continuous_id)
  have h2 : Continuous (fun t : ℝ => (u - t) * Real.log |u - t| - (u - t)) := by
    have hlog : Continuous (fun t : ℝ => (u - t) * Real.log (u - t)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    simp_rw [Real.log_abs]
    exact hlog.sub (continuous_const.sub continuous_id)
  exact h1.sub h2

private lemma hasDerivAt_const_sub_id (c t : ℝ) :
    HasDerivAt (fun x : ℝ => c - x) (-1) t := by
  have h := (hasDerivAt_const t c).fun_sub (hasDerivAt_id' t)
  simpa using h

private lemma hasDerivAt_id_sub_const (c t : ℝ) :
    HasDerivAt (fun x : ℝ => x - c) 1 t := by
  have h := (hasDerivAt_id' t).fun_sub (hasDerivAt_const t c)
  simpa using h

lemma hasDerivAt_Ival_left {u v t : ℝ} (huv : u < v) (htu : t < u) :
    HasDerivAt (fun x => Ival u v x) (Real.log (u - t) - Real.log (v - t)) t := by
  have heq : ∀ᶠ x in nhds t, Ival u v x = g (v - x) - g (u - x) := by
    filter_upwards [gt_mem_nhds htu] with x hx
    exact Ival_eq_left (le_of_lt hx) (le_of_lt huv)
  have h1 : HasDerivAt (fun x => g (v - x)) (Real.log (v - t) * (-1)) t :=
    (hasDerivAt_g (by linarith)).comp t (hasDerivAt_const_sub_id v t)
  have h2 : HasDerivAt (fun x => g (u - x)) (Real.log (u - t) * (-1)) t :=
    (hasDerivAt_g (by linarith)).comp t (hasDerivAt_const_sub_id u t)
  have hsub := h1.fun_sub h2
  have hval : Real.log (v - t) * (-1) - Real.log (u - t) * (-1) =
      Real.log (u - t) - Real.log (v - t) := by ring
  rw [hval] at hsub
  exact hsub.congr_of_eventuallyEq heq

lemma hasDerivAt_Ival_right {u v t : ℝ} (huv : u < v) (hvt : v < t) :
    HasDerivAt (fun x => Ival u v x) (Real.log (t - u) - Real.log (t - v)) t := by
  have heq : ∀ᶠ x in nhds t, Ival u v x = g (x - u) - g (x - v) := by
    filter_upwards [lt_mem_nhds hvt] with x hx
    exact Ival_eq_right (le_of_lt huv) (le_of_lt hx)
  have h1 : HasDerivAt (fun x => g (x - u)) (Real.log (t - u) * 1) t :=
    (hasDerivAt_g (by linarith)).comp t (hasDerivAt_id_sub_const u t)
  have h2 : HasDerivAt (fun x => g (x - v)) (Real.log (t - v) * 1) t :=
    (hasDerivAt_g (by linarith)).comp t (hasDerivAt_id_sub_const v t)
  have hsub := h1.fun_sub h2
  simp only [mul_one] at hsub
  exact hsub.congr_of_eventuallyEq heq

lemma hasDerivAt_Ival_mid {u v t : ℝ} (hut : u < t) (htv : t < v) :
    HasDerivAt (fun x => Ival u v x) (Real.log (t - u) - Real.log (v - t)) t := by
  have heq : ∀ᶠ x in nhds t, Ival u v x = g (x - u) + g (v - x) := by
    filter_upwards [lt_mem_nhds hut, gt_mem_nhds htv] with x hx1 hx2
    exact Ival_eq_mid (le_of_lt hx1) (le_of_lt hx2)
  have h1 : HasDerivAt (fun x => g (x - u)) (Real.log (t - u) * 1) t :=
    (hasDerivAt_g (by linarith)).comp t (hasDerivAt_id_sub_const u t)
  have h2 : HasDerivAt (fun x => g (v - x)) (Real.log (v - t) * (-1)) t :=
    (hasDerivAt_g (by linarith)).comp t (hasDerivAt_const_sub_id v t)
  have hadd := h1.fun_add h2
  have hval : Real.log (t - u) * 1 + Real.log (v - t) * (-1) =
      Real.log (t - u) - Real.log (v - t) := by ring
  rw [hval] at hadd
  exact hadd.congr_of_eventuallyEq heq

/-- Concavity tangent upper bound for $I(u, v; t)$ on $t \le u$ (at tangent point $t_m < u$). -/
lemma Ival_le_tangent_left {u v tm t : ℝ} (huv : u < v) (htm : tm < u) (ht : t ≤ u) :
    Ival u v t ≤ Ival u v tm + (Real.log (u - tm) - Real.log (v - tm)) * (t - tm) := by
  have hanti : ∀ c1 c2 : ℝ, c1 < c2 → c2 < u →
      Real.log (u - c2) - Real.log (v - c2) ≤ Real.log (u - c1) - Real.log (v - c1) := by
    intro c1 c2 h12 h2u
    have hu1 : 0 < u - c1 := by linarith
    have hu2 : 0 < u - c2 := by linarith
    have hv1 : 0 < v - c1 := by linarith
    have hv2 : 0 < v - c2 := by linarith
    rw [← Real.log_div (ne_of_gt hu2) (ne_of_gt hv2),
        ← Real.log_div (ne_of_gt hu1) (ne_of_gt hv1)]
    apply Real.log_le_log (div_pos hu2 hv2)
    rw [div_le_div_iff₀ hv2 hv1]
    nlinarith
  rcases lt_trichotomy t tm with hlt | rfl | hgt
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (fun x => Ival u v x)
      (fun x => Real.log (u - x) - Real.log (v - x)) hlt
      (continuous_Ival u v).continuousOn
      (fun x hx => hasDerivAt_Ival_left huv (lt_trans hx.2 htm))
    have hd : Real.log (u - tm) - Real.log (v - tm) ≤ Real.log (u - c) - Real.log (v - c) :=
      hanti c tm hc.2 htm
    have hpos : 0 < tm - t := by linarith
    have heq : Ival u v tm - Ival u v t = (Real.log (u - c) - Real.log (v - c)) * (tm - t) := by
      rw [hsl, div_mul_cancel₀ _ (ne_of_gt hpos)]
    nlinarith
  · simp
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (fun x => Ival u v x)
      (fun x => Real.log (u - x) - Real.log (v - x)) hgt
      (continuous_Ival u v).continuousOn
      (fun x hx => hasDerivAt_Ival_left huv (lt_of_lt_of_le hx.2 ht))
    have hd : Real.log (u - c) - Real.log (v - c) ≤ Real.log (u - tm) - Real.log (v - tm) :=
      hanti tm c hc.1 (lt_of_lt_of_le hc.2 ht)
    have hpos : 0 < t - tm := by linarith
    have heq : Ival u v t - Ival u v tm = (Real.log (u - c) - Real.log (v - c)) * (t - tm) := by
      rw [hsl, div_mul_cancel₀ _ (ne_of_gt hpos)]
    nlinarith

/-- Concavity tangent upper bound for $I(u, v; t)$ on $t \ge v$ (at tangent point $t_m > v$). -/
lemma Ival_le_tangent_right {u v tm t : ℝ} (huv : u < v) (htm : v < tm) (ht : v ≤ t) :
    Ival u v t ≤ Ival u v tm + (Real.log (tm - u) - Real.log (tm - v)) * (t - tm) := by
  have hanti : ∀ c1 c2 : ℝ, v < c1 → c1 < c2 →
      Real.log (c2 - u) - Real.log (c2 - v) ≤ Real.log (c1 - u) - Real.log (c1 - v) := by
    intro c1 c2 hv1 h12
    have hu1 : 0 < c1 - u := by linarith
    have hu2 : 0 < c2 - u := by linarith
    have hv1' : 0 < c1 - v := by linarith
    have hv2' : 0 < c2 - v := by linarith
    rw [← Real.log_div (ne_of_gt hu2) (ne_of_gt hv2'),
        ← Real.log_div (ne_of_gt hu1) (ne_of_gt hv1')]
    apply Real.log_le_log (div_pos hu2 hv2')
    rw [div_le_div_iff₀ hv2' hv1']
    nlinarith
  rcases lt_trichotomy t tm with hlt | rfl | hgt
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (fun x => Ival u v x)
      (fun x => Real.log (x - u) - Real.log (x - v)) hlt
      (continuous_Ival u v).continuousOn
      (fun x hx => hasDerivAt_Ival_right huv (lt_of_le_of_lt ht hx.1))
    have hd : Real.log (tm - u) - Real.log (tm - v) ≤ Real.log (c - u) - Real.log (c - v) :=
      hanti c tm (lt_of_le_of_lt ht hc.1) hc.2
    have hpos : 0 < tm - t := by linarith
    have heq : Ival u v tm - Ival u v t = (Real.log (c - u) - Real.log (c - v)) * (tm - t) := by
      rw [hsl, div_mul_cancel₀ _ (ne_of_gt hpos)]
    nlinarith
  · simp
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (fun x => Ival u v x)
      (fun x => Real.log (x - u) - Real.log (x - v)) hgt
      (continuous_Ival u v).continuousOn
      (fun x hx => hasDerivAt_Ival_right huv (lt_trans htm hx.1))
    have hd : Real.log (c - u) - Real.log (c - v) ≤ Real.log (tm - u) - Real.log (tm - v) :=
      hanti tm c htm hc.1
    have hpos : 0 < t - tm := by linarith
    have heq : Ival u v t - Ival u v tm = (Real.log (c - u) - Real.log (c - v)) * (t - tm) := by
      rw [hsl, div_mul_cancel₀ _ (ne_of_gt hpos)]
    nlinarith

/-- Convexity secant upper bound for $I(u, v; t)$ on $[t_L, t_R] \subseteq [u, v]$. -/
lemma Ival_le_secant_mid {u v tL tR t : ℝ} (huL : u ≤ tL) (hLR : tL < tR) (hRv : tR ≤ v)
    (htL : tL ≤ t) (htR : t ≤ tR) :
    Ival u v t ≤ (Ival u v tL + Ival u v tR) / 2 +
      ((Ival u v tR - Ival u v tL) / (tR - tL)) * (t - (tL + tR) / 2) := by
  have hLRpos : 0 < tR - tL := by linarith
  rcases eq_or_lt_of_le htL with rfl | h1
  · field_simp; ring_nf; linarith
  rcases eq_or_lt_of_le htR with rfl | h2
  · field_simp; ring_nf; linarith
  obtain ⟨c1, hc1, hsl1⟩ := exists_hasDerivAt_eq_slope (fun x => Ival u v x)
    (fun x => Real.log (x - u) - Real.log (v - x)) h1
    (continuous_Ival u v).continuousOn
    (fun x hx => hasDerivAt_Ival_mid (lt_of_le_of_lt huL hx.1) (lt_of_lt_of_le (lt_trans hx.2 h2) hRv))
  obtain ⟨c2, hc2, hsl2⟩ := exists_hasDerivAt_eq_slope (fun x => Ival u v x)
    (fun x => Real.log (x - u) - Real.log (v - x)) h2
    (continuous_Ival u v).continuousOn
    (fun x hx => hasDerivAt_Ival_mid (lt_of_le_of_lt huL (lt_trans h1 hx.1)) (lt_of_lt_of_le hx.2 hRv))
  have hc12 : c1 < c2 := lt_trans hc1.2 hc2.1
  have hlog1 : Real.log (c1 - u) ≤ Real.log (c2 - u) :=
    Real.log_le_log (by linarith [hc1.1]) (by linarith)
  have hlog2 : Real.log (v - c2) ≤ Real.log (v - c1) :=
    Real.log_le_log (by linarith [hc2.2]) (by linarith)
  have hsl_le : (Ival u v t - Ival u v tL) / (t - tL) ≤ (Ival u v tR - Ival u v t) / (tR - t) := by
    rw [← hsl1, ← hsl2]; linarith
  have hcross : (Ival u v t - Ival u v tL) * (tR - t) ≤ (Ival u v tR - Ival u v t) * (t - tL) :=
    (div_le_div_iff₀ (by linarith) (by linarith)).mp hsl_le
  have hgoal_mul : Ival u v t * (tR - tL) ≤
      ((Ival u v tL + Ival u v tR) / 2 +
        ((Ival u v tR - Ival u v tL) / (tR - tL)) * (t - (tL + tR) / 2)) * (tR - tL) := by
    have hsimp : ((Ival u v tL + Ival u v tR) / 2 +
        ((Ival u v tR - Ival u v tL) / (tR - tL)) * (t - (tL + tR) / 2)) * (tR - tL) =
        Ival u v tL * (tR - t) + Ival u v tR * (t - tL) := by
      field_simp; ring
    rw [hsimp]
    linarith
  exact le_of_mul_le_mul_right hgoal_mul hLRpos

/-! ### Exact Sweep Constant $H(r) \le 2\log(1 + \sqrt{2}) < 2$ -/

/-- Exact value of the normalized hole-sweep integral $H(r) = \int_0^1 \log\frac{s+r}{|s-r|}\,ds$. -/
noncomputable def H_sweep (r : ℝ) : ℝ :=
  (1 + r) * Real.log (1 + r) - (1 - r) * Real.log (1 - r) - 2 * r * Real.log r

lemma integral_sweep_eq_H {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫ s in (0 : ℝ)..1, (Real.log (s + r) - Real.log |s - r|) = H_sweep r := by
  have heq_fn : (fun s : ℝ => Real.log (s + r)) = (fun s : ℝ => Real.log |s - (-r)|) := by
    ext s; rw [Real.log_abs]; congr 1; ring
  have hint1 : IntervalIntegrable (fun s => Real.log (s + r)) volume 0 1 := by
    rw [heq_fn]; exact intervalIntegrable_log_abs_sub 0 1 (-r)
  have hint2 : IntervalIntegrable (fun s => Real.log |s - r|) volume 0 1 :=
    intervalIntegrable_log_abs_sub 0 1 r
  rw [intervalIntegral.integral_sub hint1 hint2, heq_fn,
      integral_log_abs_sub 0 1 (-r), integral_log_abs_sub 0 1 r]
  rw [Ival_eq_left (by linarith : -r ≤ 0) (by norm_num : (0 : ℝ) ≤ 1),
      Ival_eq_mid (le_of_lt hr0) hr1]
  unfold g H_sweep
  have h1 : (1 : ℝ) - -r = 1 + r := by ring
  have h2 : (0 : ℝ) - -r = r := by ring
  have h3 : r - 0 = r := by ring
  rw [h1, h2, h3]
  ring

private lemma hasDerivAt_H_sweep {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt H_sweep (Real.log ((1 - r ^ 2) / r ^ 2)) r := by
  have h1 : HasDerivAt (fun x : ℝ => (1 + x) * Real.log (1 + x))
      (1 * Real.log (1 + r) + (1 + r) * ((1 + r)⁻¹ * 1)) r := by
    have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
      have := (hasDerivAt_const r (1 : ℝ)).fun_add (hasDerivAt_id' r)
      simpa using this
    exact hlin.fun_mul ((Real.hasDerivAt_log (by linarith)).comp r hlin)
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
      ((-1) * Real.log (1 - r) + (1 - r) * ((1 - r)⁻¹ * (-1))) r := by
    have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) r := hasDerivAt_const_sub_id 1 r
    exact hlin.fun_mul ((Real.hasDerivAt_log (by linarith)).comp r hlin)
  have h3 : HasDerivAt (fun x : ℝ => 2 * x * Real.log x)
      ((2 * 1) * Real.log r + (2 * r) * r⁻¹) r := by
    have hlin : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) r :=
      (hasDerivAt_id' r).const_mul 2
    exact hlin.fun_mul (Real.hasDerivAt_log (ne_of_gt hr0))
  have hall := (h1.fun_sub h2).fun_sub h3
  have hval : 1 * Real.log (1 + r) + (1 + r) * ((1 + r)⁻¹ * 1) -
      ((-1) * Real.log (1 - r) + (1 - r) * ((1 - r)⁻¹ * (-1))) -
      (2 * 1 * Real.log r + 2 * r * r⁻¹) = Real.log ((1 - r ^ 2) / r ^ 2) := by
    have hp1 : 1 + r ≠ 0 := by linarith
    have hp2 : 1 - r ≠ 0 := by linarith
    have hrne : r ≠ 0 := ne_of_gt hr0
    have hcancel : (1 + r) * ((1 + r)⁻¹ * 1) = 1 := by field_simp
    have hcancel2 : (1 - r) * ((1 - r)⁻¹ * (-1)) = -1 := by field_simp
    have hcancel3 : 2 * r * r⁻¹ = 2 := by field_simp
    rw [hcancel, hcancel2, hcancel3]
    have hprod : (1 - r ^ 2) = (1 + r) * (1 - r) := by ring
    rw [hprod, Real.log_div (mul_ne_zero hp1 hp2) (pow_ne_zero 2 hrne),
        Real.log_mul hp1 hp2, Real.log_pow]
    push_cast
    ring
  rwa [hval] at hall

private lemma continuousOn_H_sweep : ContinuousOn H_sweep (Set.Ioc (0 : ℝ) 1) := by
  have h1 : Continuous (fun x : ℝ => (1 + x) * Real.log (1 + x)) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id)
  have h2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have h3 : Continuous (fun x : ℝ => 2 * (x * Real.log x)) :=
    continuous_const.mul Real.continuous_mul_log
  have hEq : H_sweep = fun x =>
      (1 + x) * Real.log (1 + x) - (1 - x) * Real.log (1 - x) - 2 * (x * Real.log x) := by
    ext x; unfold H_sweep; ring
  rw [hEq]
  exact ((h1.sub h2).sub h3).continuousOn

/-- Exact bound $H(r) \le 2$ for all $r \in (0, 1]$, via $H(r) \le H(1/\sqrt{2}) = 2\log(1+\sqrt{2}) < 2\log(5/2) < 2$. -/
lemma H_sweep_le_two {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) : H_sweep r ≤ 2 := by
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc0 : 0 < c := inv_pos.mpr hsq2_pos
  have hc_sq : c ^ 2 = 1 / 2 := by
    dsimp only [c]; rw [inv_pow, hsq2_sq]; norm_num
  have hc1 : c < 1 := by
    have : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact inv_lt_one_of_one_lt₀ this
  have hle_c : H_sweep r ≤ H_sweep c := by
    rcases lt_trichotomy r c with hlt | rfl | hgt
    · have hmono : MonotoneOn H_sweep (Set.Icc r c) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc r c)
        · exact continuousOn_H_sweep.mono (fun x hx => ⟨lt_of_lt_of_le hr0 hx.1, le_trans hx.2 (le_of_lt hc1)⟩)
        · intro x hx
          rw [interior_Icc] at hx
          exact (hasDerivAt_H_sweep (lt_trans hr0 hx.1) (lt_trans hx.2 hc1)).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hasDerivAt_H_sweep (lt_trans hr0 hx.1) (lt_trans hx.2 hc1)).deriv]
          apply Real.log_nonneg
          rw [one_le_div (sq_pos_of_pos (lt_trans hr0 hx.1))]
          have hxc : x ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith [hr0, hx.1]) (le_of_lt hx.2)
          linarith [hc_sq]
      exact hmono (Set.left_mem_Icc.mpr (le_of_lt hlt)) (Set.right_mem_Icc.mpr (le_of_lt hlt)) (le_of_lt hlt)
    · exact le_refl _
    · have hanti : AntitoneOn H_sweep (Set.Icc c r) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc c r)
        · exact continuousOn_H_sweep.mono (fun x hx => ⟨lt_of_lt_of_le hc0 hx.1, le_trans hx.2 hr1⟩)
        · intro x hx
          rw [interior_Icc] at hx
          exact (hasDerivAt_H_sweep (lt_trans hc0 hx.1) (lt_of_lt_of_le hx.2 hr1)).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hasDerivAt_H_sweep (lt_trans hc0 hx.1) (lt_of_lt_of_le hx.2 hr1)).deriv]
          apply Real.log_nonpos (le_of_lt (div_pos (by nlinarith [hc0, hx.1, hx.2, hr1]) (sq_pos_of_pos (lt_trans hc0 hx.1))))
          rw [div_le_one (sq_pos_of_pos (lt_trans hc0 hx.1))]
          have hcx : c ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith [hc0, hx.1]) (le_of_lt hx.1)
          linarith [hc_sq]
      exact hanti (Set.left_mem_Icc.mpr (le_of_lt hgt)) (Set.right_mem_Icc.mpr (le_of_lt hgt)) (le_of_lt hgt)
  have hHc_eq : H_sweep c = 2 * Real.log (1 + Real.sqrt 2) := by
    have hp1 : 0 < 1 + c := by linarith
    have hp2 : 0 < 1 - c := by linarith
    have hprod_eq : (1 + c) * (1 - c) = c ^ 2 := by nlinarith [hc_sq]
    have hquot_eq : (1 + c) / (1 - c) = (1 + Real.sqrt 2) ^ 2 := by
      have hc_mul : c * Real.sqrt 2 = 1 := inv_mul_cancel₀ (ne_of_gt hsq2_pos)
      rw [div_eq_iff (ne_of_gt hp2)]
      nlinarith [hsq2_sq, hc_mul]
    have hlog_prod : Real.log (1 + c) + Real.log (1 - c) = 2 * Real.log c := by
      rw [← Real.log_mul (ne_of_gt hp1) (ne_of_gt hp2), hprod_eq, Real.log_pow]
      push_cast; ring
    have hlog_quot : Real.log (1 + c) - Real.log (1 - c) = 2 * Real.log (1 + Real.sqrt 2) := by
      rw [← Real.log_div (ne_of_gt hp1) (ne_of_gt hp2), hquot_eq, Real.log_pow]
      push_cast; ring
    unfold H_sweep
    nlinarith
  have hlt_52 : 1 + Real.sqrt 2 < 5 / 2 := by
    have : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)]
      norm_num
    linarith
  have hlog_lt_one : Real.log (1 + Real.sqrt 2) < 1 := by
    calc Real.log (1 + Real.sqrt 2)
        < Real.log (5 / 2) := Real.log_lt_log (by linarith) hlt_52
      _ < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
      _ = 1 := Real.log_exp 1
  linarith

/-! ### Weighted AM–GM & Single-Hole Sweep Inequalities -/

/-- Weighted concavity of `Real.log` directly from `Real.log_le_sub_one_of_pos`. -/
lemma weighted_log_le {α β x y : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β = 1)
    (hx : 0 < x) (hy : 0 < y) :
    α * Real.log x + β * Real.log y ≤ Real.log (α * x + β * y) := by
  have hm : 0 < α * x + β * y := by
    rcases eq_or_lt_of_le hα with rfl | hαp
    · have : β = 1 := by linarith
      subst this; simpa using hy
    · nlinarith
  have h1 : Real.log (x / (α * x + β * y)) ≤ x / (α * x + β * y) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx hm)
  have h2 : Real.log (y / (α * x + β * y)) ≤ y / (α * x + β * y) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hy hm)
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt hm)] at h1
  rw [Real.log_div (ne_of_gt hy) (ne_of_gt hm)] at h2
  have hcomb : α * (x / (α * x + β * y) - 1) + β * (y / (α * x + β * y) - 1) = 0 := by
    have hm0 : α * x + β * y ≠ 0 := ne_of_gt hm
    field_simp
    nlinarith
  have h1' := mul_le_mul_of_nonneg_left h1 hα
  have h2' := mul_le_mul_of_nonneg_left h2 hβ
  have hsum_log : (α + β) * Real.log (α * x + β * y) = Real.log (α * x + β * y) := by
    rw [hsum, one_mul]
  linarith

/-- Pointwise sweep difference `D(u, v, t, x) = (v-x)/(v-u) log|u-t| + (x-u)/(v-u) log|v-t| - log|x-t|`. -/
noncomputable def sweepDiff (u v t x : ℝ) : ℝ :=
  ((v - x) / (v - u)) * Real.log |u - t| + ((x - u) / (v - u)) * Real.log |v - t| -
    Real.log |x - t|

lemma sweepDiff_nonpos_of_not_mem {u v t x : ℝ} (huv : u < v) (hux : u ≤ x) (hxv : x ≤ v)
    (ht_out : t < u ∨ v < t) : sweepDiff u v t x ≤ 0 := by
  have hL : 0 < v - u := by linarith
  let α : ℝ := (v - x) / (v - u)
  let β : ℝ := (x - u) / (v - u)
  have hα : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hL)
  have hβ : 0 ≤ β := div_nonneg (by linarith) (le_of_lt hL)
  have hsum : α + β = 1 := by dsimp only [α, β]; field_simp; ring
  unfold sweepDiff
  rcases ht_out with htu | hvt
  · have hu : 0 < u - t := by linarith
    have hv : 0 < v - t := by linarith
    have hx : 0 < x - t := by linarith
    rw [abs_of_pos hu, abs_of_pos hv, abs_of_pos hx]
    have hcomb : α * (u - t) + β * (v - t) = x - t := by
      dsimp only [α, β]; field_simp; ring
    have h := weighted_log_le hα hβ hsum hu hv
    rw [hcomb] at h
    dsimp only [α, β] at h
    linarith
  · have hu : 0 < t - u := by linarith
    have hv : 0 < t - v := by linarith
    have hx : 0 < t - x := by linarith
    rw [abs_sub_comm u t, abs_sub_comm v t, abs_sub_comm x t,
        abs_of_pos hu, abs_of_pos hv, abs_of_pos hx]
    have hcomb : α * (t - u) + β * (t - v) = t - x := by
      dsimp only [α, β]; field_simp; ring
    have h := weighted_log_le hα hβ hsum hu hv
    rw [hcomb] at h
    dsimp only [α, β] at h
    linarith

lemma sweepDiff_le_inside {u v t x : ℝ} (hut : u < t) (htv : t < v)
    (hux : u < x) (hxv : x < v) :
    sweepDiff u v t x ≤ Real.log ((x - u) + (t - u)) - Real.log |x - t| := by
  have hL : 0 < v - u := by linarith
  let α : ℝ := (v - x) / (v - u)
  let β : ℝ := (x - u) / (v - u)
  have hα : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hL)
  have hβ : 0 ≤ β := div_nonneg (by linarith) (le_of_lt hL)
  have hsum : α + β = 1 := by dsimp only [α, β]; field_simp; ring
  have h1 : 0 < t - u := by linarith
  have h2 : 0 < v - t := by linarith
  have habs1 : |u - t| = t - u := by rw [abs_sub_comm, abs_of_pos h1]
  have habs2 : |v - t| = v - t := abs_of_pos h2
  unfold sweepDiff
  rw [habs1, habs2]
  have hconc := weighted_log_le hα hβ hsum h1 h2
  have hmean_le : α * (t - u) + β * (v - t) ≤ (x - u) + (t - u) := by
    have hid : ((x - u) + (t - u)) - (α * (t - u) + β * (v - t)) =
        2 * (x - u) * (t - u) / (v - u) := by
      dsimp only [α, β]; field_simp; ring
    have hnn : 0 ≤ 2 * (x - u) * (t - u) / (v - u) := by positivity
    linarith
  have hmean_pos : 0 < α * (t - u) + β * (v - t) := by
    have : 0 < β := div_pos (by linarith) hL
    nlinarith
  have hlog_le : Real.log (α * (t - u) + β * (v - t)) ≤ Real.log ((x - u) + (t - u)) :=
    Real.log_le_log hmean_pos hmean_le
  dsimp only [α, β] at hconc
  linarith

/-- Clamping helper: `clamp e0 e1 x = min (max x e0) e1`. -/
def clamp (e0 e1 x : ℝ) : ℝ := min (max x e0) e1

lemma clamp_mono {e0 e1 x y : ℝ} (hxy : x ≤ y) : clamp e0 e1 x ≤ clamp e0 e1 y :=
  min_le_min_right e1 (max_le_max_right e0 hxy)

lemma clamp_le_right (e0 e1 x : ℝ) : clamp e0 e1 x ≤ e1 := min_le_right _ _

lemma left_le_clamp {e0 e1 x : ℝ} (he : e0 ≤ e1) : e0 ≤ clamp e0 e1 x :=
  le_min (le_max_right x e0) he

lemma clamp_eq_left_of_le {e0 e1 x : ℝ} (he : e0 ≤ e1) (hx : x ≤ e0) : clamp e0 e1 x = e0 := by
  simp [clamp, max_eq_right hx, min_eq_left he]

lemma clamp_eq_right_of_ge {e0 e1 x : ℝ} (he : e0 ≤ e1) (hx : e1 ≤ x) : clamp e0 e1 x = e1 := by
  simp [clamp, max_eq_left (le_trans he hx), min_eq_right hx]

lemma clamp_Icc_subset {u v e0 e1 : ℝ} (he : e0 ≤ e1) (hlo : clamp e0 e1 u < clamp e0 e1 v) :
    u ≤ clamp e0 e1 u ∧ clamp e0 e1 v ≤ v ∧ e0 ≤ clamp e0 e1 u ∧ clamp e0 e1 v ≤ e1 := by
  have h1 : clamp e0 e1 u < e1 := lt_of_lt_of_le hlo (min_le_right _ _)
  have hu_le : max u e0 < e1 := by
    by_contra hge
    have hge' : e1 ≤ max u e0 := not_lt.mp hge
    have : clamp e0 e1 u = e1 := min_eq_right hge'
    linarith
  have hcu : clamp e0 e1 u = max u e0 := min_eq_left (le_of_lt hu_le)
  have h2 : e0 < clamp e0 e1 v := lt_of_le_of_lt (left_le_clamp he) hlo
  have hv_gt : e0 < v := by
    by_contra hle
    have hle' : v ≤ e0 := not_lt.mp hle
    have : clamp e0 e1 v = e0 := clamp_eq_left_of_le he hle'
    linarith
  have hcv : clamp e0 e1 v = min v e1 := by
    simp only [clamp, max_eq_left (le_of_lt hv_gt)]
  exact ⟨by rw [hcu]; exact le_max_left u e0,
         by rw [hcv]; exact min_le_left v e1,
         left_le_clamp he, clamp_le_right e0 e1 v⟩

/-- Swept endpoint-weight integral for a single hole `(u, v)` and subinterval `[lo, hi]`. -/
noncomputable def holeSweepDelta (u v lo hi t : ℝ) : ℝ :=
  (∫ x in lo..hi, (v - x) / (v - u)) * Real.log |u - t| +
  (∫ x in lo..hi, (x - u) / (v - u)) * Real.log |v - t| -
  Ival lo hi t

lemma holeSweepDelta_self (u v lo t : ℝ) : holeSweepDelta u v lo lo t = 0 := by
  simp [holeSweepDelta, Ival_self]

private lemma intervalIntegrable_log_shift_add (u t lo hi : ℝ) :
    IntervalIntegrable (fun x => Real.log ((x - u) + (t - u))) volume lo hi := by
  have heq : (fun x : ℝ => Real.log ((x - u) + (t - u))) =
      (fun x : ℝ => Real.log |x - (2 * u - t)|) := by
    ext x; rw [Real.log_abs]; congr 1; ring
  rw [heq]
  exact intervalIntegrable_log_abs_sub lo hi (2 * u - t)

lemma holeSweepDelta_nonpos_of_not_mem {u v lo hi t : ℝ} (huv : u < v)
    (hlo_hi : lo ≤ hi) (hu_lo : u ≤ lo) (hi_v : hi ≤ v) (ht_out : t < u ∨ v < t) :
    holeSweepDelta u v lo hi t ≤ 0 := by
  unfold holeSweepDelta
  rw [← integral_log_abs_sub lo hi t]
  have hint1 : IntervalIntegrable (fun x => (v - x) / (v - u)) volume lo hi :=
    ((continuous_const.sub continuous_id).div_const _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x => (x - u) / (v - u)) volume lo hi :=
    ((continuous_id.sub continuous_const).div_const _).intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun x => Real.log |x - t|) volume lo hi :=
    intervalIntegrable_log_abs_sub lo hi t
  have hint_lhs : IntervalIntegrable (fun x => sweepDiff u v t x) volume lo hi :=
    ((hint1.mul_const _).add (hint2.mul_const _)).sub hint3
  have hrew : (∫ x in lo..hi, (v - x) / (v - u)) * Real.log |u - t| +
      (∫ x in lo..hi, (x - u) / (v - u)) * Real.log |v - t| -
      ∫ x in lo..hi, Real.log |x - t| =
      ∫ x in lo..hi, sweepDiff u v t x := by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_add (hint1.mul_const _) (hint2.mul_const _),
        ← intervalIntegral.integral_sub ((hint1.mul_const _).add (hint2.mul_const _)) hint3]
    rfl
  rw [hrew, ← intervalIntegral.integral_zero (a := lo) (b := hi)]
  exact intervalIntegral.integral_mono_on hlo_hi hint_lhs intervalIntegrable_const
    (fun x hx => sweepDiff_nonpos_of_not_mem huv (le_trans hu_lo hx.1) (le_trans hx.2 hi_v) ht_out)

lemma holeSweepDelta_le_integral_inside {u v lo hi t : ℝ} (hut : u < t) (htv : t < v)
    (hlo_hi : lo ≤ hi) (hu_lo : u ≤ lo) (hi_v : hi ≤ v) :
    holeSweepDelta u v lo hi t ≤
      ∫ x in lo..hi, (Real.log ((x - u) + (t - u)) - Real.log |x - t|) := by
  unfold holeSweepDelta
  rw [← integral_log_abs_sub lo hi t]
  have hint1 : IntervalIntegrable (fun x => (v - x) / (v - u)) volume lo hi :=
    ((continuous_const.sub continuous_id).div_const _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x => (x - u) / (v - u)) volume lo hi :=
    ((continuous_id.sub continuous_const).div_const _).intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun x => Real.log |x - t|) volume lo hi :=
    intervalIntegrable_log_abs_sub lo hi t
  have hint_lhs : IntervalIntegrable (fun x => sweepDiff u v t x) volume lo hi :=
    ((hint1.mul_const _).add (hint2.mul_const _)).sub hint3
  have hint_rhs : IntervalIntegrable
      (fun x => Real.log ((x - u) + (t - u)) - Real.log |x - t|) volume lo hi :=
    (intervalIntegrable_log_shift_add u t lo hi).sub hint3
  have hrew : (∫ x in lo..hi, (v - x) / (v - u)) * Real.log |u - t| +
      (∫ x in lo..hi, (x - u) / (v - u)) * Real.log |v - t| -
      ∫ x in lo..hi, Real.log |x - t| =
      ∫ x in lo..hi, sweepDiff u v t x := by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_add (hint1.mul_const _) (hint2.mul_const _),
        ← intervalIntegral.integral_sub ((hint1.mul_const _).add (hint2.mul_const _)) hint3]
    rfl
  rw [hrew]
  apply intervalIntegral.integral_mono_ae_restrict hlo_hi hint_lhs hint_rhs
  have hne_ae : ∀ᵐ x ∂(volume.restrict (Set.Icc lo hi)), x ≠ u ∧ x ≠ v := by
    have h1 : ∀ᵐ x ∂volume, x ≠ u := by rw [ae_iff]; simp
    have h2 : ∀ᵐ x ∂volume, x ≠ v := by rw [ae_iff]; simp
    exact ae_restrict_of_ae (h1.and h2)
  filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with x hx ⟨hxu, hxv⟩
  have hux : u < x := lt_of_le_of_ne (le_trans hu_lo hx.1) hxu.symm
  have hx_lt_v : x < v := lt_of_le_of_ne (le_trans hx.2 hi_v) hxv
  exact sweepDiff_le_inside hut htv hux hx_lt_v

lemma integral_sweep_kernel_nonneg {u t lo hi : ℝ} (hut : u < t) (hlo_hi : lo ≤ hi) (hu_lo : u ≤ lo) :
    0 ≤ ∫ x in lo..hi, (Real.log ((x - u) + (t - u)) - Real.log |x - t|) := by
  have hint3 : IntervalIntegrable (fun x => Real.log |x - t|) volume lo hi :=
    intervalIntegrable_log_abs_sub lo hi t
  have hint_rhs : IntervalIntegrable
      (fun x => Real.log ((x - u) + (t - u)) - Real.log |x - t|) volume lo hi :=
    (intervalIntegrable_log_shift_add u t lo hi).sub hint3
  rw [← intervalIntegral.integral_zero (a := lo) (b := hi)]
  apply intervalIntegral.integral_mono_ae_restrict hlo_hi intervalIntegrable_const hint_rhs
  have hne_ae : ∀ᵐ x ∂(volume.restrict (Set.Icc lo hi)), x ≠ t :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with x hx hxt
  have habs_pos : 0 < |x - t| := abs_pos.mpr (sub_ne_zero.mpr hxt)
  have hle : |x - t| ≤ (x - u) + (t - u) := by
    rcases le_total x t with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith [hu_lo, hx.1]
    · rw [abs_of_nonneg (by linarith)]; linarith [hut]
  linarith [Real.log_le_log habs_pos hle]

lemma integral_sweep_full_le {u v t : ℝ} (hut : u < t) (ht1 : t ≤ 1) (htv : t < v) :
    ∫ x in u..(min v 1), (Real.log ((x - u) + (t - u)) - Real.log |x - t|) ≤
      2 * (min v 1 - u) := by
  let L : ℝ := min v 1 - u
  have hLpos : 0 < L := by
    dsimp only [L]
    have : u < min v 1 := lt_min (lt_trans hut htv) (lt_of_lt_of_le hut ht1)
    linarith
  let r : ℝ := (t - u) / L
  have hr0 : 0 < r := div_pos (by linarith) hLpos
  have hr1 : r ≤ 1 := by
    dsimp only [r, L]
    rw [div_le_one hLpos]
    have : t ≤ min v 1 := le_min (le_of_lt htv) ht1
    linarith
  have hsub : ∫ x in u..(min v 1), (Real.log ((x - u) + (t - u)) - Real.log |x - t|) =
      L * ∫ s in (0 : ℝ)..1, (Real.log (s + r) - Real.log |s - r|) := by
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun x => Real.log ((x - u) + (t - u)) - Real.log |x - t|) (a := (0 : ℝ)) (b := 1)
      (c := L) (d := u) (ne_of_gt hLpos)
    have h0 : L * 0 + u = u := by ring
    have h1 : L * 1 + u = min v 1 := by dsimp only [L]; ring
    rw [h0, h1] at hcomp
    have hmul : L * ∫ s in (0 : ℝ)..1, (Real.log ((L * s + u - u) + (t - u)) - Real.log |L * s + u - t|) =
        ∫ x in u..(min v 1), (Real.log ((x - u) + (t - u)) - Real.log |x - t|) := by
      have h := congrArg (L * ·) hcomp
      simp only [smul_eq_mul] at h
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hLpos), one_mul] at h
      exact h
    rw [← hmul]
    congr 1
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ s ∂volume, s ≠ r := by rw [ae_iff]; simp
    filter_upwards [hne] with s hsr hs
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have htu : t - u = L * r := by dsimp only [r]; field_simp
    have heq1 : (L * s + u - u) + (t - u) = L * (s + r) := by linarith
    have heq2 : |L * s + u - t| = L * |s - r| := by
      have : L * s + u - t = L * (s - r) := by linarith
      rw [this, abs_mul, abs_of_pos hLpos]
    have hsr_pos : s + r ≠ 0 := ne_of_gt (by linarith [hs.1, hr0])
    rw [heq1, heq2, Real.log_mul (ne_of_gt hLpos) hsr_pos,
        Real.log_mul (ne_of_gt hLpos) (abs_ne_zero.mpr (sub_ne_zero.mpr hsr))]
    ring
  rw [hsub, integral_sweep_eq_H hr0 hr1]
  nlinarith [H_sweep_le_two hr0 hr1]

/-! ### Valid Monotone Block Structure & Lemma 3 (`sweep_contradiction`) -/

/-- Monotone contiguous block specification on `[c_0, 1]` with `c_0 ≥ b`. -/
def ValidBlocks (b : ℝ) : List (ℝ × ℝ × ℝ) → Prop
  | [] => True
  | (u, v, ρ) :: rest =>
    b ≤ u ∧ u < v ∧ 0 ≤ ρ ∧ ValidBlocksTail v ρ rest
where
  ValidBlocksTail (prevV prevRho : ℝ) : List (ℝ × ℝ × ℝ) → Prop
    | [] => prevV = 1
    | (u, v, ρ) :: rest =>
      u = prevV ∧ u < v ∧ prevRho ≤ ρ ∧ ValidBlocksTail v ρ rest

/-- Upper density lookup $\rho_{\sup}(t_{\mathrm{hi}})$ matching `CellEval.findPen`. -/
noncomputable def findPenReal (t_hi : ℝ) : List (ℝ × ℝ × ℝ) → ℝ
  | [] => 0
  | (_, v, ρ) :: rest => if t_hi ≤ v ∨ rest.isEmpty then 2 * ρ else findPenReal t_hi rest

/-- Exact Lemma 3 penalty coefficient matching `CellEval.getPen`. -/
noncomputable def sweepPen (blocks : List (ℝ × ℝ × ℝ)) (b s_in t : ℝ) : ℝ :=
  match blocks with
  | [] => 0
  | (e0, _, _) :: _ =>
    if 0 < s_in ∧ b < t then
      let t_hi := min 1 (t + s_in)
      if e0 < t_hi then findPenReal t_hi blocks else 0
    else 0

lemma validBlocks_tail_le_one {prevV prevRho : ℝ} {rest : List (ℝ × ℝ × ℝ)}
    (hv : ValidBlocks.ValidBlocksTail prevV prevRho rest) : prevV ≤ 1 := by
  induction rest generalizing prevV prevRho with
  | nil => exact le_of_eq hv
  | cons hd tl ih =>
    rcases hd with ⟨u, v, ρ⟩
    rcases hv with ⟨hu, huv, _, hrest⟩
    rw [← hu]
    exact le_trans (le_of_lt huv) (ih hrest)

lemma validBlocks_elem_props {b : ℝ} {blocks : List (ℝ × ℝ × ℝ)} (hb : ValidBlocks b blocks) :
    ∀ blk ∈ blocks, b ≤ blk.1 ∧ blk.1 < blk.2.1 ∧ blk.2.1 ≤ 1 ∧ 0 ≤ blk.2.2 := by
  cases blocks with
  | nil => intro _ h; cases h
  | cons hd tl =>
    rcases hd with ⟨u0, v0, ρ0⟩
    rcases hb with ⟨hbu0, hu0v0, hρ0, htail⟩
    have haux : ∀ (pv pρ : ℝ) (l : List (ℝ × ℝ × ℝ)),
        b ≤ pv → 0 ≤ pρ → ValidBlocks.ValidBlocksTail pv pρ l →
        ∀ blk ∈ l, b ≤ blk.1 ∧ blk.1 < blk.2.1 ∧ blk.2.1 ≤ 1 ∧ 0 ≤ blk.2.2 := by
      intro pv pρ l
      induction l generalizing pv pρ with
      | nil => intro _ _ _ _ h; cases h
      | cons x xs ih =>
        intro hbp hpρ ht blk hmem
        rcases x with ⟨u, v, ρ⟩
        rcases ht with ⟨hu, huv, hρle, hrest⟩
        subst hu
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact ⟨hbp, huv, validBlocks_tail_le_one hrest, le_trans hpρ hρle⟩
        · exact ih v ρ (le_trans hbp (le_of_lt huv)) (le_trans hpρ hρle) hrest blk hmem'
    intro blk hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ⟨hbu0, hu0v0, validBlocks_tail_le_one htail, hρ0⟩
    · exact haux v0 ρ0 tl (le_trans hbu0 (le_of_lt hu0v0)) hρ0 htail blk hmem'

lemma findPenReal_ge_two_mul_of_lt {t_hi : ℝ} {blocks : List (ℝ × ℝ × ℝ)} {b : ℝ}
    (hb : ValidBlocks b blocks) :
    ∀ blk ∈ blocks, blk.1 < t_hi → 2 * blk.2.2 ≤ findPenReal t_hi blocks := by
  cases blocks with
  | nil => intro _ h; cases h
  | cons hd tl =>
    rcases hd with ⟨u0, v0, ρ0⟩
    rcases hb with ⟨_, hu0v0, _, htail⟩
    have haux : ∀ (u v ρ : ℝ) (rest : List (ℝ × ℝ × ℝ)),
        u < v → ValidBlocks.ValidBlocksTail v ρ rest →
        ∀ blk ∈ (u, v, ρ) :: rest, blk.1 < t_hi →
        2 * blk.2.2 ≤ findPenReal t_hi ((u, v, ρ) :: rest) := by
      intro u v ρ rest
      induction rest generalizing u v ρ with
      | nil =>
        intro _ _ blk hmem _
        simp only [List.mem_singleton] at hmem
        subst hmem
        simp [findPenReal]
      | cons x xs ih =>
        intro huv ht blk hmem hlt
        rcases x with ⟨u2, v2, ρ2⟩
        rcases ht with ⟨hu2, hu2v2, hρle, hrest⟩
        subst hu2
        rw [findPenReal]
        simp only [List.isEmpty_cons, Bool.false_eq_true, or_false]
        split_ifs with hcond
        · rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact le_refl _
          · exfalso
            have hge_tail : ∀ (pv pρ : ℝ) (l : List (ℝ × ℝ × ℝ)),
                ValidBlocks.ValidBlocksTail pv pρ l → ∀ y ∈ l, pv ≤ y.1 := by
              intro pv pρ l
              induction l generalizing pv pρ with
              | nil => intro _ _ h; cases h
              | cons z zs ih2 =>
                intro htz y hy
                rcases z with ⟨zu, zv, zρ⟩
                rcases htz with ⟨hzu, hzuv, _, hzrest⟩
                subst hzu
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact le_refl _
                · exact le_trans (le_of_lt hzuv) (ih2 zv zρ hzrest y hy')
            have := hge_tail u2 ρ ((u2, v2, ρ2) :: xs) ⟨rfl, hu2v2, hρle, hrest⟩ blk hmem'
            linarith
        · rcases List.mem_cons.mp hmem with rfl | hmem'
          · have h2le : 2 * ρ2 ≤ findPenReal t_hi ((u2, v2, ρ2) :: xs) :=
              ih u2 v2 ρ2 hu2v2 hrest (u2, v2, ρ2) (List.mem_cons_self ..) (not_le.mp hcond)
            linarith
          · exact ih u2 v2 ρ2 hu2v2 hrest blk hmem' hlt
    exact haux u0 v0 ρ0 tl hu0v0 htail

lemma findPenReal_nonneg {t_hi : ℝ} {blocks : List (ℝ × ℝ × ℝ)} {b : ℝ}
    (hb : ValidBlocks b blocks) : 0 ≤ findPenReal t_hi blocks := by
  cases blocks with
  | nil => simp [findPenReal]
  | cons hd tl =>
    rcases hd with ⟨u0, v0, ρ0⟩
    rcases hb with ⟨_, _, hρ0, htail⟩
    have haux : ∀ (u v ρ : ℝ) (rest : List (ℝ × ℝ × ℝ)),
        0 ≤ ρ → ValidBlocks.ValidBlocksTail v ρ rest →
        0 ≤ findPenReal t_hi ((u, v, ρ) :: rest) := by
      intro u v ρ rest
      induction rest generalizing u v ρ with
      | nil => intro hρ _; simp [findPenReal]; linarith
      | cons x xs ih =>
        intro hρ ht
        rcases x with ⟨u2, v2, ρ2⟩
        rcases ht with ⟨hu2, _, hρle, hrest⟩
        subst hu2
        rw [findPenReal]
        simp only [List.isEmpty_cons, Bool.false_eq_true, or_false]
        split_ifs
        · linarith
        · exact ih u2 v2 ρ2 (le_trans hρ hρle) hrest
    exact haux u0 v0 ρ0 tl hρ0 htail

/-- Telescoping sum over consecutive pairs of a list `zs`. -/
private lemma list_zip_tail_telescope (F : ℝ → ℝ) :
    ∀ (zs : List ℝ) (hne : zs ≠ []),
      ((zs.zip zs.tail).map fun p => F p.2 - F p.1).sum =
        F (zs.getLast hne) - F (zs.head hne)
  | [], hne => absurd rfl hne
  | [a], _ => by simp
  | a :: b :: rest, _ => by
    have hne' : b :: rest ≠ [] := List.cons_ne_nil b rest
    have ih := list_zip_tail_telescope F (b :: rest) hne'
    simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons,
      List.head_cons, List.getLast_cons hne'] at ih ⊢
    linarith

/-- Sum of clamped `Ival`s over `zs.zip zs.tail` equals `Ival e0 e1 t`. -/
private lemma sum_clamped_Ival {zs : List ℝ} (hne : zs ≠ []) {e0 e1 t : ℝ}
    (he : e0 ≤ e1) (hhead : zs.head hne ≤ e0) (hlast : e1 ≤ zs.getLast hne) :
    ((zs.zip zs.tail).map fun p => Ival (clamp e0 e1 p.1) (clamp e0 e1 p.2) t).sum =
      Ival e0 e1 t := by
  have h := list_zip_tail_telescope (fun x => F_log t (clamp e0 e1 x)) zs hne
  rw [clamp_eq_left_of_le he hhead, clamp_eq_right_of_ge he hlast] at h
  exact h

/-- Sum of nonnegative integrals of a function `φ ≥ 0` over contiguous blocks in `[u, m]`
is at most `∫ x in u..m, φ x`. -/
private lemma sum_blocks_integral_le {φ : ℝ → ℝ} {u m : ℝ} (hum : u ≤ m)
    (hint : ∀ a b, u ≤ a → a ≤ b → b ≤ m → IntervalIntegrable φ volume a b)
    (hnn : ∀ a b, u ≤ a → a ≤ b → b ≤ m → 0 ≤ ∫ x in a..b, φ x)
    {blocks : List (ℝ × ℝ × ℝ)} {b0 : ℝ} (hb : ValidBlocks b0 blocks) :
    (blocks.map fun blk => ∫ x in (clamp blk.1 blk.2.1 u)..(clamp blk.1 blk.2.1 m), φ x).sum ≤
      ∫ x in u..m, φ x := by
  cases blocks with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact hnn u m (le_refl u) hum (le_refl m)
  | cons hd tl =>
    rcases hd with ⟨u0, v0, ρ0⟩
    rcases hb with ⟨_, hu0v0, _, htail⟩
    have hchain : ∀ (c0 v ρ : ℝ) (rest : List (ℝ × ℝ × ℝ)),
        c0 ≤ v → ValidBlocks.ValidBlocksTail v ρ rest →
        (((c0, v, ρ) :: rest).map fun blk =>
          ∫ x in (clamp blk.1 blk.2.1 u)..(clamp blk.1 blk.2.1 m), φ x).sum =
          ∫ x in (clamp c0 1 u)..(clamp c0 1 m), φ x := by
      intro c0 v ρ rest
      induction rest generalizing c0 v ρ with
      | nil =>
        intro _ ht
        have hv1 : v = 1 := ht
        subst hv1
        simp
      | cons x xs ih =>
        intro hc0v ht
        rcases x with ⟨u2, v2, ρ2⟩
        rcases ht with ⟨hu2, hu2v2, _, hrest⟩
        subst hu2
        rw [List.map_cons, List.sum_cons, ih u2 v2 ρ2 (le_of_lt hu2v2) hrest]
        have hv1 : u2 ≤ 1 := le_trans (le_of_lt hu2v2) (validBlocks_tail_le_one hrest)
        have hc01 : c0 ≤ 1 := le_trans hc0v hv1
        rcases le_total m u2 with hmv | hvm
        · have h1 : clamp c0 u2 m = clamp c0 1 m := by
            simp only [clamp]; rw [min_eq_left (max_le hmv hc0v), min_eq_left (max_le (le_trans hmv hv1) hc01)]
          have h2 : clamp c0 u2 u = clamp c0 1 u := by
            simp only [clamp]; rw [min_eq_left (max_le (le_trans hum hmv) hc0v), min_eq_left (max_le (le_trans (le_trans hum hmv) hv1) hc01)]
          have h3 : clamp u2 1 u = u2 := clamp_eq_left_of_le hv1 (le_trans hum hmv)
          have h4 : clamp u2 1 m = u2 := clamp_eq_left_of_le hv1 hmv
          rw [h1, h2, h3, h4, intervalIntegral.integral_same, add_zero]
        · rcases le_total u2 u with hvu | huv
          · have h1 : clamp c0 u2 u = u2 := clamp_eq_right_of_ge hc0v hvu
            have h2 : clamp c0 u2 m = u2 := clamp_eq_right_of_ge hc0v (le_trans hvu hum)
            have h3 : clamp u2 1 u = clamp c0 1 u := by
              simp only [clamp]; rw [max_eq_left hvu, max_eq_left (le_trans hc0v hvu)]
            have h4 : clamp u2 1 m = clamp c0 1 m := by
              simp only [clamp]; rw [max_eq_left (le_trans hvu hum), max_eq_left (le_trans hc0v (le_trans hvu hum))]
            rw [h1, h2, h3, h4, intervalIntegral.integral_same, zero_add]
          · have h1 : clamp c0 u2 u = clamp c0 1 u := by
              simp only [clamp]; rw [min_eq_left (max_le huv hc0v), min_eq_left (max_le (le_trans huv hv1) hc01)]
            have h2 : clamp c0 u2 m = u2 := clamp_eq_right_of_ge hc0v hvm
            have h3 : clamp u2 1 u = u2 := clamp_eq_left_of_le hv1 huv
            have h4 : clamp u2 1 m = clamp c0 1 m := by
              simp only [clamp]; rw [max_eq_left hvm, max_eq_left (le_trans hc0v hvm)]
            rw [h1, h2, h3, h4]
            have ha_ge : u ≤ clamp c0 1 u := by
              rcases le_total u c0 with huc | hcu
              · rw [clamp_eq_left_of_le hc01 huc]; exact huc
              · rw [clamp, max_eq_left hcu, min_eq_left (le_trans huv hv1)]
            have hb_le : clamp c0 1 m ≤ m := by
              rcases le_total m 1 with hm1 | h1m
              · rw [clamp, max_eq_left (le_trans hc0v hvm), min_eq_left hm1]
              · rw [clamp_eq_right_of_ge hc01 h1m]; exact h1m
            have ha_v : clamp c0 1 u ≤ u2 := by
              rw [← h1]; exact clamp_le_right c0 u2 u
            have hv_b : u2 ≤ clamp c0 1 m := by
              rw [← h4]; exact left_le_clamp hv1
            exact intervalIntegral.integral_add_adjacent_intervals
              (hint _ _ ha_ge ha_v (le_trans hv_b hb_le))
              (hint _ _ (le_trans ha_ge ha_v) hv_b hb_le)
    rw [hchain u0 v0 ρ0 tl (le_of_lt hu0v0) htail]
    have hu01 : u0 ≤ 1 := le_trans (le_of_lt hu0v0) (validBlocks_tail_le_one htail)
    set lo := clamp u0 1 u
    set hi := clamp u0 1 m
    rcases eq_or_lt_of_le (show lo ≤ hi from clamp_mono hum) with heq | hlt
    · rw [heq, intervalIntegral.integral_same]
      exact hnn u m (le_refl u) hum (le_refl m)
    · obtain ⟨hulo, him, _, _⟩ := clamp_Icc_subset hu01 hlt
      have h1 : (∫ x in u..lo, φ x) + (∫ x in lo..hi, φ x) = ∫ x in u..hi, φ x :=
        intervalIntegral.integral_add_adjacent_intervals
          (hint u lo (le_refl u) hulo (le_trans (le_of_lt hlt) him))
          (hint lo hi hulo (le_of_lt hlt) him)
      have h2 : (∫ x in u..hi, φ x) + (∫ x in hi..m, φ x) = ∫ x in u..m, φ x :=
        intervalIntegral.integral_add_adjacent_intervals
          (hint u hi (le_refl u) (le_trans hulo (le_of_lt hlt)) him)
          (hint hi m (le_trans hulo (le_of_lt hlt)) him (le_refl m))
      have hnn1 := hnn u lo (le_refl u) hulo (le_trans (le_of_lt hlt) him)
      have hnn2 := hnn hi m (le_trans hulo (le_of_lt hlt)) him (le_refl m)
      linarith

/-- **Lemma 3 (Disjoint-Hole Endpoint-Sweep Contradiction)**:
Given canonical decomposition `cd` of an admissible polynomial `f`, nonnegative point weights
`w1, w2, w3`, and valid monotone blocks `blocks`, if the swept kernel upper bound is strictly
negative at every root `t ∈ f.roots`, then `False`. -/
theorem sweep_contradiction {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    {w1 w2 w3 : ℝ} (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    {blocks : List (ℝ × ℝ × ℝ)} (hblk : ValidBlocks cd.b blocks)
    (hneg : ∀ t ∈ f.roots,
      w1 * Real.log |t + cd.a| + w2 * Real.log |t - cd.b| + w3 * Real.log |1 + cd.R - t| +
      (blocks.map fun blk => blk.2.2 * Ival blk.1 blk.2.1 t).sum +
      sweepPen blocks cd.b cd.s_in t * cd.s_in < 0) : False := by
  classical
  let pairs := cd.zs.zip cd.zs.tail
  let isE : ℝ × ℝ → Prop := fun p => ∀ x ∈ Set.Icc p.1 p.2, x ∈ escapeSet f
  let pieceVal : (ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun p blk =>
    let lo := clamp blk.1 blk.2.1 p.1
    let hi := clamp blk.1 blk.2.1 p.2
    if isE p then
      blk.2.2 * ∫ x in lo..hi, logPot f x
    else
      blk.2.2 * ((∫ x in lo..hi, (p.2 - x) / (p.2 - p.1)) * logPot f p.1 +
                 (∫ x in lo..hi, (x - p.1) / (p.2 - p.1)) * logPot f p.2)
  let pieceKer : (ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ → ℝ := fun p blk t =>
    let lo := clamp blk.1 blk.2.1 p.1
    let hi := clamp blk.1 blk.2.1 p.2
    if isE p then
      blk.2.2 * Ival lo hi t
    else
      blk.2.2 * ((∫ x in lo..hi, (p.2 - x) / (p.2 - p.1)) * Real.log |p.1 - t| +
                 (∫ x in lo..hi, (x - p.1) / (p.2 - p.1)) * Real.log |p.2 - t|)
  have hpairs_lt : ∀ p ∈ pairs, p.1 < p.2 ∧ p.1 ∈ escapeSet f ∧ p.2 ∈ escapeSet f := by
    intro p hp
    have hlt : p.1 < p.2 := by
      have : ∀ (l : List ℝ), l.Pairwise (· < ·) → ∀ q ∈ l.zip l.tail, q.1 < q.2 := by
        intro l
        induction l with
        | nil => intro _ _ h; cases h
        | cons a tl ih =>
          cases tl with
          | nil => intro _ _ h; cases h
          | cons b rest =>
            intro hs q hq
            simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hq
            rcases List.pairwise_cons.mp hs with ⟨ha, htl⟩
            rcases hq with rfl | hq'
            · exact ha b (List.mem_cons_self ..)
            · exact ih htl q hq'
      exact this cd.zs cd.hzs_sorted p hp
    have hmem := List.of_mem_zip hp
    exact ⟨hlt, cd.hzs_E p.1 hmem.1, cd.hzs_E p.2 (List.mem_of_mem_tail hmem.2)⟩
  -- 1. Every pieceVal is nonnegative
  have hpiece_nn : ∀ p ∈ pairs, ∀ blk ∈ blocks, 0 ≤ pieceVal p blk := by
    intro p hp blk hbm
    obtain ⟨huv, huE, hvE⟩ := hpairs_lt p hp
    obtain ⟨_, he01, _, hρ0⟩ := validBlocks_elem_props hblk blk hbm
    dsimp only [pieceVal]
    set lo := clamp blk.1 blk.2.1 p.1
    set hi := clamp blk.1 blk.2.1 p.2
    have hlo_hi : lo ≤ hi := clamp_mono (le_of_lt huv)
    split_ifs with hE
    · apply mul_nonneg hρ0
      rcases eq_or_lt_of_le hlo_hi with heq | hlt
      · rw [heq, intervalIntegral.integral_same]
      · obtain ⟨hulo, hiv, _, _⟩ := clamp_Icc_subset (le_of_lt he01) hlt
        exact intervalIntegral.integral_nonneg hlo_hi (fun x hx =>
          logPot_nonneg_of_escape hf (hE x ⟨le_trans hulo hx.1, le_trans hx.2 hiv⟩))
    · apply mul_nonneg hρ0
      rcases eq_or_lt_of_le hlo_hi with heq | hlt
      · rw [heq, intervalIntegral.integral_same, intervalIntegral.integral_same]; norm_num
      · obtain ⟨hulo, hiv, _, _⟩ := clamp_Icc_subset (le_of_lt he01) hlt
        have hm1 : 0 ≤ ∫ x in lo..hi, (p.2 - x) / (p.2 - p.1) :=
          intervalIntegral.integral_nonneg hlo_hi (fun x hx =>
            div_nonneg (by linarith [hx.2, hiv]) (by linarith))
        have hm2 : 0 ≤ ∫ x in lo..hi, (x - p.1) / (p.2 - p.1) :=
          intervalIntegral.integral_nonneg hlo_hi (fun x hx =>
            div_nonneg (by linarith [hx.1, hulo]) (by linarith))
        have hpu := logPot_nonneg_of_escape hf huE
        have hpv := logPot_nonneg_of_escape hf hvE
        nlinarith
  -- 2. Every pieceVal equals ∑ r ∈ f.roots, pieceKer p blk r
  have hpiece_eq : ∀ p ∈ pairs, ∀ blk ∈ blocks,
      pieceVal p blk = (f.roots.map (pieceKer p blk)).sum := by
    intro p hp blk hbm
    obtain ⟨huv, _, _⟩ := hpairs_lt p hp
    obtain ⟨_, he01, _, _⟩ := validBlocks_elem_props hblk blk hbm
    dsimp only [pieceVal, pieceKer]
    set lo := clamp blk.1 blk.2.1 p.1
    set hi := clamp blk.1 blk.2.1 p.2
    have hlo_hi : lo ≤ hi := clamp_mono (le_of_lt huv)
    split_ifs with hE
    · rcases eq_or_lt_of_le hlo_hi with heq | hlt
      · simp [heq, Ival_self]
      · have hlog_int : ∫ x in lo..hi, logPot f x =
            (f.roots.map fun r => Ival lo hi r).sum := by
          unfold logPot
          generalize f.roots = s
          induction s using Multiset.induction_on with
          | empty => simp
          | cons r t ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons]
            have hr := intervalIntegrable_log_abs_sub lo hi r
            have ht_int : IntervalIntegrable (fun x => (t.map fun q => Real.log |x - q|).sum)
                volume lo hi := by
              clear ih hr
              induction t using Multiset.induction_on with
              | empty => simp
              | cons q t' ih2 =>
                simp only [Multiset.map_cons, Multiset.sum_cons]
                exact (intervalIntegrable_log_abs_sub lo hi q).add ih2
            rw [intervalIntegral.integral_add hr ht_int, integral_log_abs_sub lo hi r, ih]
        rw [hlog_int]
        generalize f.roots = s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons r t ih => simp only [Multiset.map_cons, Multiset.sum_cons]; linarith
    · simp only [logPot]
      generalize f.roots = s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons r t ih => simp only [Multiset.map_cons, Multiset.sum_cons]; linarith
  -- 3. Total functional T is nonnegative
  let T_blk : ℝ := (pairs.map fun p => (blocks.map fun blk => pieceVal p blk).sum).sum
  have hT_blk_nn : 0 ≤ T_blk := by
    apply List.sum_nonneg
    intro y hy
    rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
    apply List.sum_nonneg
    intro z hz
    rcases List.mem_map.mp hz with ⟨blk, hbm, rfl⟩
    exact hpiece_nn p hp blk hbm
  let T : ℝ := w1 * logPot f (-cd.a) + w2 * logPot f cd.b + w3 * logPot f (1 + cd.R) + T_blk
  have hT_nn : 0 ≤ T := by
    have h1 := logPot_nonneg_of_escape hf cd.haE
    have h2 := logPot_nonneg_of_escape hf cd.hbE
    have h3 := logPot_nonneg_of_escape hf cd.hRE
    nlinarith
  -- 4. Express T as ∑ t ∈ f.roots, Φ_actual t
  let Φ_actual : ℝ → ℝ := fun t =>
    w1 * Real.log |t + cd.a| + w2 * Real.log |t - cd.b| + w3 * Real.log |1 + cd.R - t| +
    (pairs.map fun p => (blocks.map fun blk => pieceKer p blk t).sum).sum
  have hT_eq : T = (f.roots.map Φ_actual).sum := by
    have hTblk_eq : T_blk =
        (f.roots.map fun t => (pairs.map fun p => (blocks.map fun blk => pieceKer p blk t).sum).sum).sum := by
      have h1 : T_blk = (pairs.map fun p =>
          (f.roots.map fun t => (blocks.map fun blk => pieceKer p blk t).sum).sum).sum := by
        dsimp only [T_blk]
        congr 1
        apply List.map_congr_left
        intro p hp
        have hinner : (blocks.map fun blk => pieceVal p blk) =
            (blocks.map fun blk => (f.roots.map (pieceKer p blk)).sum) :=
          List.map_congr_left (fun blk hbm => hpiece_eq p hp blk hbm)
        rw [hinner, list_multiset_swap]
      rw [h1, list_multiset_swap]
    dsimp only [T, Φ_actual]
    rw [hTblk_eq]
    simp only [logPot]
    have ha_abs : ∀ t : ℝ, |-cd.a - t| = |t + cd.a| := fun t => by
      rw [← abs_neg]; congr 1; ring
    have hb_abs : ∀ t : ℝ, |cd.b - t| = |t - cd.b| := fun t => abs_sub_comm cd.b t
    simp_rw [ha_abs, hb_abs]
    generalize f.roots = s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r t ih => simp only [Multiset.map_cons, Multiset.sum_cons]; linarith
  -- 5. Bound Φ_actual t < 0 for every root t ∈ f.roots
  have hΦ_le : ∀ t ∈ f.roots, Φ_actual t < 0 := by
    intro t ht
    have hbound := hneg t ht
    suffices hle : (pairs.map fun p => (blocks.map fun blk => pieceKer p blk t).sum).sum ≤
        (blocks.map fun blk => blk.2.2 * Ival blk.1 blk.2.1 t).sum +
        sweepPen blocks cd.b cd.s_in t * cd.s_in by
      dsimp only [Φ_actual]; linarith
    let deltaTerm : (ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun p blk =>
      if isE p then 0
      else blk.2.2 * holeSweepDelta p.1 p.2 (clamp blk.1 blk.2.1 p.1) (clamp blk.1 blk.2.1 p.2) t
    have hsplit_ker : ∀ p blk, pieceKer p blk t =
        blk.2.2 * Ival (clamp blk.1 blk.2.1 p.1) (clamp blk.1 blk.2.1 p.2) t + deltaTerm p blk := by
      intro p blk
      dsimp only [pieceKer, deltaTerm, holeSweepDelta]
      split_ifs <;> ring
    have hdecomp : (pairs.map fun p => (blocks.map fun blk => pieceKer p blk t).sum).sum =
        (blocks.map fun blk => blk.2.2 * Ival blk.1 blk.2.1 t).sum +
        (pairs.map fun p => (blocks.map fun blk => deltaTerm p blk).sum).sum := by
      have h1 : (pairs.map fun p => (blocks.map fun blk => pieceKer p blk t).sum).sum =
          (pairs.map fun p =>
            (blocks.map fun blk => blk.2.2 * Ival (clamp blk.1 blk.2.1 p.1) (clamp blk.1 blk.2.1 p.2) t).sum +
            (blocks.map fun blk => deltaTerm p blk).sum).sum := by
        congr 1; apply List.map_congr_left; intro p _
        rw [← list_sum_add]
        congr 1; apply List.map_congr_left; intro blk _; exact hsplit_ker p blk
      rw [h1, list_sum_add]
      congr 1
      rw [list_swap_sum]
      congr 1
      apply List.map_congr_left
      intro blk hbm
      obtain ⟨hb_e0, he01, he1_1, _⟩ := validBlocks_elem_props hblk blk hbm
      rw [← list_mul_sum]
      congr 1
      exact sum_clamped_Ival cd.hzs_ne (le_of_lt he01)
        (by rw [cd.hzs_head]; exact hb_e0)
        (by rw [cd.hzs_last]; linarith [cd.hR, he1_1])
    rw [hdecomp]
    suffices hdelta : (pairs.map fun p => (blocks.map fun blk => deltaTerm p blk).sum).sum ≤
        sweepPen blocks cd.b cd.s_in t * cd.s_in by linarith
    have hpair_nonpos_out : ∀ p ∈ pairs, ¬ (p.1 < t ∧ t < p.2) →
        (blocks.map fun blk => deltaTerm p blk).sum ≤ 0 := by
      intro p hp hnot
      obtain ⟨huv, huE, hvE⟩ := hpairs_lt p hp
      have hne1 : p.1 ≠ t := admissible_ne_root_of_escape huE t ht
      have hne2 : p.2 ≠ t := admissible_ne_root_of_escape hvE t ht
      have ht_out : t < p.1 ∨ p.2 < t := by
        rcases lt_or_gt_of_ne hne1.symm with h | h
        · exact Or.inl h
        · right
          rcases lt_or_gt_of_ne hne2.symm with h2 | h2
          · exact absurd ⟨h, h2⟩ hnot
          · exact h2
      apply list_sum_nonpos
      intro y hy
      rcases List.mem_map.mp hy with ⟨blk, hbm, rfl⟩
      obtain ⟨_, he01, _, hρ0⟩ := validBlocks_elem_props hblk blk hbm
      dsimp only [deltaTerm]
      split_ifs with hE
      · exact le_refl 0
      · apply mul_nonpos_of_nonneg_of_nonpos hρ0
        have hlo_hi : clamp blk.1 blk.2.1 p.1 ≤ clamp blk.1 blk.2.1 p.2 :=
          clamp_mono (le_of_lt huv)
        rcases eq_or_lt_of_le hlo_hi with heq | hlt
        · rw [heq, holeSweepDelta_self]
        · obtain ⟨hulo, hiv, _, _⟩ := clamp_Icc_subset (le_of_lt he01) hlt
          exact holeSweepDelta_nonpos_of_not_mem huv hlo_hi hulo hiv ht_out
    have hpair_in : ∀ p ∈ pairs, p.1 < t ∧ t < p.2 →
        (blocks.map fun blk => deltaTerm p blk).sum ≤ sweepPen blocks cd.b cd.s_in t * cd.s_in := by
      intro p hp ⟨hpt1, hpt2⟩
      obtain ⟨huv, _, _⟩ := hpairs_lt p hp
      have htI := admissible_roots_mem_Icc hf t ht
      have hp1_ge_b : cd.b ≤ p.1 := by
        have hmem := (List.of_mem_zip hp).1
        have : ∀ (l : List ℝ) (hne : l ≠ []), l.Pairwise (· < ·) → ∀ x ∈ l, l.head hne ≤ x := by
          intro l hne hs x hx
          cases l with
          | nil => exact absurd rfl hne
          | cons hd tl =>
            simp only [List.head_cons]
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact le_refl _
            · exact le_of_lt ((List.pairwise_cons.mp hs).1 x hx')
        rw [← cd.hzs_head]
        exact this cd.zs cd.hzs_ne cd.hzs_sorted p.1 hmem
      have hnotE : ¬ isE p := by
        intro hE
        exact admissible_ne_root_of_escape (hE t ⟨le_of_lt hpt1, le_of_lt hpt2⟩) t ht rfl
      have hstep := cd.hzs_step p.1 p.2 hp
      have hS_prop : Set.Ioo p.1 p.2 ⊆ sublevelSet f ∧ (p.1 < 1 → min p.2 1 - p.1 ≤ cd.s_in) :=
        hstep.resolve_left hnotE
      have hp1_lt_1 : p.1 < 1 := lt_of_lt_of_le hpt1 htI.2
      have hLin_le_s : min p.2 1 - p.1 ≤ cd.s_in := hS_prop.2 hp1_lt_1
      have hLin_pos : 0 < min p.2 1 - p.1 := by
        have : p.1 < min p.2 1 := lt_min huv hp1_lt_1
        linarith
      have hs_pos : 0 < cd.s_in := lt_of_lt_of_le hLin_pos hLin_le_s
      have hbt : cd.b < t := lt_of_le_of_lt hp1_ge_b hpt1
      cases hblks_eq : blocks with
      | nil => simp [sweepPen]
      | cons hd tl =>
        rcases hd with ⟨e0, v0, ρ0⟩
        rw [← hblks_eq]
        set m : ℝ := min p.2 1
        set t_hi : ℝ := min 1 (t + cd.s_in)
        have hm_le_thi : m ≤ t_hi := le_min (min_le_right p.2 1) (by linarith [hLin_le_s, hpt1])
        have hclamp_m : ∀ blk ∈ blocks, clamp blk.1 blk.2.1 p.2 = clamp blk.1 blk.2.1 m := by
          intro blk hbm
          obtain ⟨_, he01, he1_1, _⟩ := validBlocks_elem_props hblk blk hbm
          dsimp only [m]
          rcases le_total p.2 1 with hp2_le | hp2_ge
          · rw [min_eq_left hp2_le]
          · rw [min_eq_right hp2_ge,
                clamp_eq_right_of_ge (le_of_lt he01) (le_trans he1_1 hp2_ge),
                clamp_eq_right_of_ge (le_of_lt he01) he1_1]
        have he0_le_all : ∀ blk ∈ blocks, e0 ≤ blk.1 := by
          have hb_cons : ValidBlocks cd.b ((e0, v0, ρ0) :: tl) := hblks_eq ▸ hblk
          rcases hb_cons with ⟨_, he0v0, _, htail⟩
          have htail_ge : ∀ (pv pρ : ℝ) (l : List (ℝ × ℝ × ℝ)),
              e0 ≤ pv → ValidBlocks.ValidBlocksTail pv pρ l → ∀ blk ∈ l, e0 ≤ blk.1 := by
            intro pv pρ l
            induction l generalizing pv pρ with
            | nil => intro _ _ _ h; cases h
            | cons x xs ih =>
              intro hep ht blk hmem
              rcases x with ⟨xu, xv, xρ⟩
              rcases ht with ⟨hxu, hxuv, _, hrest⟩
              subst hxu
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · exact hep
              · exact ih xv xρ (le_trans hep (le_of_lt hxuv)) hrest blk hmem'
          intro blk hbm
          rw [hblks_eq] at hbm
          rcases List.mem_cons.mp hbm with rfl | hbm'
          · exact le_refl e0
          · exact htail_ge v0 ρ0 tl (le_of_lt he0v0) htail blk hbm'
        have hpen_eq : sweepPen blocks cd.b cd.s_in t =
            if e0 < t_hi then findPenReal t_hi blocks else 0 := by
          conv_lhs => rw [hblks_eq]
          simp only [sweepPen, hs_pos, hbt, and_self, ite_true, ← hblks_eq]
          rfl
        rw [hpen_eq]
        split_ifs with he0_lt
        · let φ : ℝ → ℝ := fun x => Real.log ((x - p.1) + (t - p.1)) - Real.log |x - t|
          let Mpen : ℝ := findPenReal t_hi blocks / 2
          have hMpen_nn : 0 ≤ Mpen := by
            dsimp only [Mpen]; linarith [findPenReal_nonneg (t_hi := t_hi) hblk]
          have hterm_le : ∀ blk ∈ blocks,
              deltaTerm p blk ≤ Mpen * ∫ x in (clamp blk.1 blk.2.1 p.1)..(clamp blk.1 blk.2.1 m), φ x := by
            intro blk hbm
            obtain ⟨_, he01, _, hρ0⟩ := validBlocks_elem_props hblk blk hbm
            dsimp only [deltaTerm]
            simp only [hnotE, ite_false]
            rw [hclamp_m blk hbm]
            set lo := clamp blk.1 blk.2.1 p.1
            set hi := clamp blk.1 blk.2.1 m
            have hlo_hi : lo ≤ hi := clamp_mono (le_of_lt (lt_min huv hp1_lt_1))
            rcases eq_or_lt_of_le hlo_hi with heq | hlt
            · rw [heq, holeSweepDelta_self, intervalIntegral.integral_same]; norm_num
            · obtain ⟨hp1_lo, hi_m, hblk1_lo, _⟩ := clamp_Icc_subset (le_of_lt he01) hlt
              have hi_p2 : hi ≤ p.2 := le_trans hi_m (min_le_left p.2 1)
              have hblk1_lt : blk.1 < t_hi := lt_of_le_of_lt hblk1_lo (lt_of_lt_of_le hlt (le_trans hi_m hm_le_thi))
              have hρ_le : blk.2.2 ≤ Mpen := by
                have h2 := findPenReal_ge_two_mul_of_lt hblk blk hbm hblk1_lt
                dsimp only [Mpen]; linarith
              have hhd := holeSweepDelta_le_integral_inside hpt1 hpt2 hlo_hi hp1_lo hi_p2
              have hint_nn := integral_sweep_kernel_nonneg hpt1 hlo_hi hp1_lo
              calc blk.2.2 * holeSweepDelta p.1 p.2 lo hi t
                  ≤ blk.2.2 * ∫ x in lo..hi, φ x := mul_le_mul_of_nonneg_left hhd hρ0
                _ ≤ Mpen * ∫ x in lo..hi, φ x := mul_le_mul_of_nonneg_right hρ_le hint_nn
          have hsum_le : (blocks.map fun blk => deltaTerm p blk).sum ≤
              Mpen * (blocks.map fun blk => ∫ x in (clamp blk.1 blk.2.1 p.1)..(clamp blk.1 blk.2.1 m), φ x).sum := by
            rw [list_mul_sum]
            exact list_sum_le blocks _ _ hterm_le
          have hint_φ : ∀ a b, p.1 ≤ a → a ≤ b → b ≤ m → IntervalIntegrable φ volume a b :=
            fun a b _ _ _ => (intervalIntegrable_log_shift_add p.1 t a b).sub
              (intervalIntegrable_log_abs_sub a b t)
          have hnn_φ : ∀ a b, p.1 ≤ a → a ≤ b → b ≤ m → 0 ≤ ∫ x in a..b, φ x :=
            fun a b ha hab _ => integral_sweep_kernel_nonneg hpt1 hab ha
          have hblk_int := sum_blocks_integral_le (le_of_lt (lt_min huv hp1_lt_1)) hint_φ hnn_φ hblk
          have hfull := integral_sweep_full_le hpt1 htI.2 hpt2
          have h2M : 2 * Mpen = findPenReal t_hi blocks := by dsimp only [Mpen]; ring
          calc (blocks.map fun blk => deltaTerm p blk).sum
              ≤ Mpen * (blocks.map fun blk => ∫ x in (clamp blk.1 blk.2.1 p.1)..(clamp blk.1 blk.2.1 m), φ x).sum := hsum_le
            _ ≤ Mpen * ∫ x in p.1..m, φ x := mul_le_mul_of_nonneg_left hblk_int hMpen_nn
            _ ≤ Mpen * (2 * (m - p.1)) := mul_le_mul_of_nonneg_left hfull hMpen_nn
            _ = findPenReal t_hi blocks * (m - p.1) := by rw [← h2M]; ring
            _ ≤ findPenReal t_hi blocks * cd.s_in :=
                mul_le_mul_of_nonneg_left hLin_le_s (findPenReal_nonneg hblk)
        · have hzero : ∀ blk ∈ blocks, deltaTerm p blk = 0 := by
            intro blk hbm
            obtain ⟨_, he01, _, _⟩ := validBlocks_elem_props hblk blk hbm
            have h1 : m ≤ blk.1 := le_trans hm_le_thi (le_trans (not_lt.mp he0_lt) (he0_le_all blk hbm))
            have h2 : p.1 ≤ blk.1 := le_trans (le_of_lt (lt_min huv hp1_lt_1)) h1
            dsimp only [deltaTerm]
            simp only [hnotE, ite_false]
            rw [hclamp_m blk hbm,
                clamp_eq_left_of_le (le_of_lt he01) h2,
                clamp_eq_left_of_le (le_of_lt he01) h1,
                holeSweepDelta_self, mul_zero]
          have hsum0 : (blocks.map fun blk => deltaTerm p blk).sum = 0 := by
            have : blocks.map (deltaTerm p) = List.replicate blocks.length 0 := by
              apply List.ext_getElem (by simp)
              intro i hi _
              simp only [List.getElem_map, List.getElem_replicate]
              exact hzero _ (List.getElem_mem _)
            rw [this, List.sum_replicate, smul_zero]
          rw [hsum0, zero_mul]
    have hpen_nn : 0 ≤ sweepPen blocks cd.b cd.s_in t * cd.s_in := by
      apply mul_nonneg _ cd.hs
      cases hblks_eq : blocks with
      | nil => simp [sweepPen]
      | cons hd tl =>
        rcases hd with ⟨e0, v0, ρ0⟩
        dsimp only [sweepPen]
        split_ifs
        · exact findPenReal_nonneg (hblks_eq ▸ hblk)
        · exact le_refl 0
        · exact le_refl 0
    have hdisj_sum : ∀ (l : List ℝ), l.Pairwise (· < ·) →
        (∀ p ∈ l.zip l.tail, ¬ (p.1 < t ∧ t < p.2) →
          (blocks.map fun blk => deltaTerm p blk).sum ≤ 0) →
        (∀ p ∈ l.zip l.tail, (p.1 < t ∧ t < p.2) →
          (blocks.map fun blk => deltaTerm p blk).sum ≤ sweepPen blocks cd.b cd.s_in t * cd.s_in) →
        ((l.zip l.tail).map fun p => (blocks.map fun blk => deltaTerm p blk).sum).sum ≤
          sweepPen blocks cd.b cd.s_in t * cd.s_in := by
      intro l
      induction l with
      | nil => intro _ _ _; simpa using hpen_nn
      | cons a tl ih =>
        cases tl with
        | nil => intro _ _ _; simpa using hpen_nn
        | cons b rest =>
          intro hsort hout hin
          simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
          rcases List.pairwise_cons.mp hsort with ⟨ha_lt, htl_sort⟩
          by_cases hmem : a < t ∧ t < b
          · have hhead := hin (a, b) (List.mem_cons_self ..) hmem
            have hrest_le : (((b :: rest).zip rest).map fun p =>
                (blocks.map fun blk => deltaTerm p blk).sum).sum ≤ 0 := by
              have hge_b : ∀ p ∈ (b :: rest).zip rest, b ≤ p.1 := by
                intro p hp
                have h1 := (List.of_mem_zip hp).1
                rcases List.mem_cons.mp h1 with hEq | h1'
                · exact le_of_eq hEq.symm
                · exact le_of_lt ((List.pairwise_cons.mp htl_sort).1 p.1 h1')
              apply list_sum_nonpos
              intro y hy
              rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
              have hp' : p ∈ (a :: b :: rest).zip (b :: rest) := List.mem_cons_of_mem (a, b) hp
              exact hout p hp' (fun h => by linarith [hge_b p hp, hmem.2, h.1])
            linarith
          · have hhead := hout (a, b) (List.mem_cons_self ..) hmem
            have htail := ih htl_sort
              (fun p hp => hout p (List.mem_cons_of_mem (a, b) hp))
              (fun p hp => hin p (List.mem_cons_of_mem (a, b) hp))
            simp only [List.tail_cons] at htail
            linarith
    exact hdisj_sum cd.zs cd.hzs_sorted hpair_nonpos_out hpair_in
  have hlt : (f.roots.map Φ_actual).sum < 0 := multiset_sum_lt_zero_of_admissible hf hΦ_le
  linarith

end Erdos1038.Sweep
