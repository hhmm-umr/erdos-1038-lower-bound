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

public import Erdos1038LowerBound.Sweep
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Rigorous Pure-Kernel Fixed-Point Logarithm Enclosures (`2^-36` Scale)

Provides an ultra-fast, pure-`Int` fixed-point logarithm evaluator `logInt (p q : Nat) : Int × Int`
at scale $S = 2^{36} = 68{,}719{,}476{,}736$ designed for Lean 4's pure kernel (`by decide`, zero
`native_decide`, zero `Rat` GCD reduction):
1. Unrolled 5-step binary scaling reduces $p/q \in [2^{-32}, 2^{32})$ to $p_1/q_1 \in [1, 2)$.
2. Balanced depth-6 binary-tree lookup `logTbl` supplies $S \cdot \log((64 + j)/64)$ for
   $j \in \{0, \dots, 64\}$ (including $\log 2$ at $j = 64$), certified automatically via a
   single `by decide` verification of the 3-term $\operatorname{atanh}$ telescoping sum at
   scale $S_2 = 2^{48}$.
3. The residual $u = (64 p_1) / ((64 + j) q_1)$ satisfies $|z| = |(u-1)/(u+1)| \le 1/256$,
   so the 2-term $\operatorname{atanh}$ approximation $2(z + z^3/3)$ encloses $\log u$ to
   within $3.6 \times 10^{-13} < 1/S$.
-/

@[expose] public section

open scoped Real
open Erdos1038.Sweep

namespace Erdos1038.LogBounds

/-- Fixed-point scale $S = 2^{36} = 68{,}719{,}476{,}736$. -/
def S : Int := Int.ofNat 68719476736

/-- Auxiliary high-precision scale $S_2 = 2^{48}$ used only to self-verify `logTbl`. -/
def S2 : Int := Int.ofNat 281474976710656

/-- Ratio $S_2 / S = 2^{12} = 4096$. -/
def SHIFT12 : Int := Int.ofNat 4096

/-- Floor integer division (`Int.ediv`, exact floor for `b > 0`). -/
def divFloor (a b : Int) : Int := a / b

/-- Ceiling integer division for `b > 0`. -/
def divCeil (a b : Int) : Int := (a + b - 1) / b

/-- Interval maximum absolute value `max |lo| |hi|`. -/
def absMax (lo hi : Int) : Int :=
  let a := if lo < 0 then -lo else lo
  let b := if hi < 0 then -hi else hi
  if a >= b then a else b

/-- Certified $S \cdot \log 2$ lower and upper bounds (`logTbl 64`). -/
def LN2_LO : Int := Int.ofNat 47632711549
def LN2_HI : Int := Int.ofNat 47632711550

/-- Balanced binary-tree lookup table enclosing $S \cdot \log((64 + j)/64)$ for $0 \le j \le 64$. -/
def logTbl (j : Nat) : Int × Int :=
  if j <= 32 then (if j <= 16 then (if j <= 8 then (if j <= 4 then (if j <= 2 then (if j <= 1 then (if j <= 0 then ((Int.ofNat 0), (Int.ofNat 0)) else ((Int.ofNat 1065439585), (Int.ofNat 1065439586))) else ((Int.ofNat 2114612281), (Int.ofNat 2114612282))) else (if j <= 3 then ((Int.ofNat 3148007345), (Int.ofNat 3148007346)) else ((Int.ofNat 4166092288), (Int.ofNat 4166092289)))) else (if j <= 6 then (if j <= 5 then ((Int.ofNat 5169314145), (Int.ofNat 5169314146)) else ((Int.ofNat 6158100654), (Int.ofNat 6158100655))) else (if j <= 7 then ((Int.ofNat 7132861348), (Int.ofNat 7132861349)) else ((Int.ofNat 8093988578), (Int.ofNat 8093988579))))) else (if j <= 12 then (if j <= 10 then (if j <= 9 then ((Int.ofNat 9041858458), (Int.ofNat 9041858459)) else ((Int.ofNat 9976831747), (Int.ofNat 9976831749))) else (if j <= 11 then ((Int.ofNat 10899254681), (Int.ofNat 10899254682)) else ((Int.ofNat 11809459732), (Int.ofNat 11809459733)))) else (if j <= 14 then (if j <= 13 then ((Int.ofNat 12707766338), (Int.ofNat 12707766339)) else ((Int.ofNat 13594481566), (Int.ofNat 13594481567))) else (if j <= 15 then ((Int.ofNat 14469900752), (Int.ofNat 14469900753)) else ((Int.ofNat 15334308083), (Int.ofNat 15334308084)))))) else (if j <= 24 then (if j <= 20 then (if j <= 18 then (if j <= 17 then ((Int.ofNat 16187977157), (Int.ofNat 16187977158)) else ((Int.ofNat 17031171499), (Int.ofNat 17031171500))) else (if j <= 19 then ((Int.ofNat 17864145052), (Int.ofNat 17864145053)) else ((Int.ofNat 18687142634), (Int.ofNat 18687142635)))) else (if j <= 22 then (if j <= 21 then ((Int.ofNat 19500400371), (Int.ofNat 19500400372)) else ((Int.ofNat 20304146104), (Int.ofNat 20304146105))) else (if j <= 23 then ((Int.ofNat 21098599770), (Int.ofNat 21098599771)) else ((Int.ofNat 21883973767), (Int.ofNat 21883973768))))) else (if j <= 28 then (if j <= 26 then (if j <= 25 then ((Int.ofNat 22660473291), (Int.ofNat 22660473292)) else ((Int.ofNat 23428296661), (Int.ofNat 23428296663))) else (if j <= 27 then ((Int.ofNat 24187635622), (Int.ofNat 24187635623)) else ((Int.ofNat 24938675630), (Int.ofNat 24938675631)))) else (if j <= 30 then (if j <= 29 then ((Int.ofNat 25681596128), (Int.ofNat 25681596129)) else ((Int.ofNat 26416570800), (Int.ofNat 26416570801))) else (if j <= 31 then ((Int.ofNat 27143767816), (Int.ofNat 27143767817)) else ((Int.ofNat 27863350063), (Int.ofNat 27863350064))))))) else (if j <= 48 then (if j <= 40 then (if j <= 36 then (if j <= 34 then (if j <= 33 then ((Int.ofNat 28575475366), (Int.ofNat 28575475367)) else ((Int.ofNat 29280296691), (Int.ofNat 29280296692))) else (if j <= 35 then ((Int.ofNat 29977962345), (Int.ofNat 29977962346)) else ((Int.ofNat 30668616166), (Int.ofNat 30668616167)))) else (if j <= 38 then (if j <= 37 then ((Int.ofNat 31352397696), (Int.ofNat 31352397697)) else ((Int.ofNat 32029442352), (Int.ofNat 32029442353))) else (if j <= 39 then ((Int.ofNat 32699881589), (Int.ofNat 32699881590)) else ((Int.ofNat 33363843051), (Int.ofNat 33363843052))))) else (if j <= 44 then (if j <= 42 then (if j <= 41 then ((Int.ofNat 34021450718), (Int.ofNat 34021450719)) else ((Int.ofNat 34672825042), (Int.ofNat 34672825043))) else (if j <= 43 then ((Int.ofNat 35318083086), (Int.ofNat 35318083087)) else ((Int.ofNat 35957338642), (Int.ofNat 35957338643)))) else (if j <= 46 then (if j <= 45 then ((Int.ofNat 36590702358), (Int.ofNat 36590702359)) else ((Int.ofNat 37218281850), (Int.ofNat 37218281851))) else (if j <= 47 then ((Int.ofNat 37840181811), (Int.ofNat 37840181812)) else ((Int.ofNat 38456504120), (Int.ofNat 38456504121)))))) else (if j <= 56 then (if j <= 52 then (if j <= 50 then (if j <= 49 then ((Int.ofNat 39067347935), (Int.ofNat 39067347936)) else ((Int.ofNat 39672809796), (Int.ofNat 39672809797))) else (if j <= 51 then ((Int.ofNat 40272983714), (Int.ofNat 40272983715)) else ((Int.ofNat 40867961255), (Int.ofNat 40867961256)))) else (if j <= 54 then (if j <= 53 then ((Int.ofNat 41457831630), (Int.ofNat 41457831631)) else ((Int.ofNat 42042681771), (Int.ofNat 42042681772))) else (if j <= 55 then ((Int.ofNat 42622596408), (Int.ofNat 42622596409)) else ((Int.ofNat 43197658147), (Int.ofNat 43197658148))))) else (if j <= 60 then (if j <= 58 then (if j <= 57 then ((Int.ofNat 43767947534), (Int.ofNat 43767947535)) else ((Int.ofNat 44333543128), (Int.ofNat 44333543129))) else (if j <= 59 then ((Int.ofNat 44894521563), (Int.ofNat 44894521564)) else ((Int.ofNat 45450957613), (Int.ofNat 45450957614)))) else (if j <= 62 then (if j <= 61 then ((Int.ofNat 46002924249), (Int.ofNat 46002924251)) else ((Int.ofNat 46550492698), (Int.ofNat 46550492699))) else (if j <= 63 then ((Int.ofNat 47093732498), (Int.ofNat 47093732499)) else ((Int.ofNat 47632711549), (Int.ofNat 47632711550)))))))

/-- Single binary down-scaling step for `scaleDown`. -/
def scaleDownStep (s e q : Nat) (st : Nat × Int) : Nat × Int :=
  if st.1 * s < q then (st.1 * s, st.2 - (e : Int)) else st

/-- Unrolled 5-step binary scaling when `p < q` and `q ≤ p * 2^32`. -/
def scaleDown (p q : Nat) : Nat × Int :=
  let st := scaleDownStep 65536 16 q (p, 0)
  let st := scaleDownStep 256 8 q st
  let st := scaleDownStep 16 4 q st
  let st := scaleDownStep 4 2 q st
  let st := scaleDownStep 2 1 q st
  if st.1 < q then (st.1 * 2, st.2 - 1) else st

/-- Single binary up-scaling step for `scaleUp`. -/
def scaleUpStep (s e p : Nat) (st : Nat × Int) : Nat × Int :=
  if st.1 * s <= p then (st.1 * s, st.2 + (e : Int)) else st

/-- Unrolled 5-step binary scaling when `q ≤ p` and `p < q * 2^32`. -/
def scaleUp (p q : Nat) : Nat × Int :=
  let st := scaleUpStep 65536 16 p (q, 0)
  let st := scaleUpStep 256 8 p st
  let st := scaleUpStep 16 4 p st
  let st := scaleUpStep 4 2 p st
  scaleUpStep 2 1 p st

/-- Core pure-`Int` logarithm step given scaled `(p1, q1, k)` with `q1 ≤ p1 < 2 * q1`. -/
def logIntCore (p1 q1 : Nat) (k : Int) : Int × Int :=
  let j := ((p1 - q1) * 128 + q1) / (2 * q1)
  let num : Int := ((64 * p1 : Nat) : Int) - (((64 + j) * q1 : Nat) : Int)
  let den : Int := (((64 * p1 + (64 + j) * q1 : Nat) : Int))
  let z0 := (num * S) / den
  let z3 := (z0 * z0 * z0) / (3 * S * S)
  let uLo := 2 * z0 + 2 * z3 - 6
  let uHi := 2 * z0 + 2 * z3 + 8
  let (tLo, tHi) := logTbl j
  if k >= 0 then
    (tLo + k * LN2_LO + uLo, tHi + k * LN2_HI + uHi)
  else
    (tLo + k * LN2_HI + uLo, tHi + k * LN2_LO + uHi)

/-- Pure-`Int` fixed-point enclosure `(lo, hi)` of `S * Real.log (p / q)`. -/
def logInt (p q : Nat) : Int × Int :=
  if p < q then
    let st := scaleDown p q
    logIntCore st.1 q st.2
  else
    let st := scaleUp p q
    logIntCore p st.1 st.2

/-- Fixed-point enclosure of `S * g(d / D)` given `lLo ≤ S * log(d / D) ≤ lHi`. -/
def gFromLog (d : Nat) (D : Int) (lLo lHi : Int) : Int × Int :=
  if d == 0 then (0, 0)
  else
    let di : Int := (d : Int)
    (divFloor (di * (lLo - S)) D, divCeil (di * (lHi - S)) D)

/-- Fixed-point enclosure of `S * g(d / D)`. -/
def gInt (d D : Nat) : Int × Int :=
  if d == 0 then (0, 0)
  else
    let (lLo, lHi) := logInt d D
    gFromLog d (D : Int) lLo lHi

/-! ### Exact Integer Division & Interval Arithmetic Lemmas -/

lemma divFloor_le_div {a b : Int} (hb : 0 < b) :
    ((divFloor a b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have hmul : divFloor a b * b ≤ a := by
    dsimp only [divFloor]
    have h := Int.ediv_mul_add_emod a b
    have hrem : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
    linarith
  exact_mod_cast hmul

lemma div_lt_divFloor_add_one {a b : Int} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) < ((divFloor a b : Int) : ℝ) + 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_lt_iff₀ hbR]
  have hlt : a < (divFloor a b + 1) * b := by
    dsimp only [divFloor]
    have h := Int.ediv_mul_add_emod a b
    have hrem : a % b < b := Int.emod_lt_of_pos a hb
    linarith
  have hltR : (a : ℝ) < (((divFloor a b + 1) * b : Int) : ℝ) := by exact_mod_cast hlt
  push_cast at hltR
  exact hltR

lemma div_le_divCeil {a b : Int} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((divCeil a b : Int) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hmul : a ≤ divCeil a b * b := by
    dsimp only [divCeil]
    have h := Int.ediv_mul_add_emod (a + b - 1) b
    have hrem : (a + b - 1) % b < b := Int.emod_lt_of_pos (a + b - 1) hb
    linarith
  exact_mod_cast hmul

lemma abs_le_absMax {lo hi : Int} {x : ℝ} (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    |x| ≤ (absMax lo hi : ℝ) := by
  have h1 : (-(absMax lo hi) : Int) ≤ lo ∧ hi ≤ absMax lo hi := by
    unfold absMax; dsimp only; split_ifs <;> omega
  have hloR : -((absMax lo hi : Int) : ℝ) ≤ (lo : ℝ) := by
    have : ((-(absMax lo hi) : Int) : ℝ) ≤ (lo : ℝ) := by exact_mod_cast h1.1
    push_cast at this; exact this
  have hhiR : (hi : ℝ) ≤ (absMax lo hi : ℝ) := by exact_mod_cast h1.2
  rw [abs_le]
  exact ⟨le_trans hloR hlo, le_trans hhi hhiR⟩

/-! ### Elementary Calculus Proofs of 2-Term and 3-Term `atanh` Bounds -/

private lemma hasDerivAt_log_one_add_div_one_sub {z : ℝ} (hz1 : -1 < z) (hz2 : z < 1) :
    HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - z ^ 2)) z := by
  have hp1 : 0 < 1 + z := by linarith
  have hp2 : 0 < 1 - z := by linarith
  have heq : ∀ᶠ x in nhds z, Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) := by
    filter_upwards [lt_mem_nhds hz1, gt_mem_nhds hz2] with x hx1 hx2
    exact Real.log_div (by linarith) (by linarith)
  have hlin1 : HasDerivAt (fun x : ℝ => 1 + x) 1 z := by
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_add (hasDerivAt_id' z)
  have hlin2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) z := by
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id' z)
  have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + z)⁻¹ * 1) z :=
    (Real.hasDerivAt_log (ne_of_gt hp1)).comp z hlin1
  have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - z)⁻¹ * (-1)) z :=
    (Real.hasDerivAt_log (ne_of_gt hp2)).comp z hlin2
  have hsub := hd1.fun_sub hd2
  have hval : (1 + z)⁻¹ * 1 - (1 - z)⁻¹ * (-1) = 2 / (1 - z ^ 2) := by
    have h1 : 1 + z ≠ 0 := ne_of_gt hp1
    have h2 : 1 - z ≠ 0 := ne_of_gt hp2
    have h3 : 1 - z ^ 2 = (1 + z) * (1 - z) := by ring
    rw [h3]; field_simp; ring
  rw [hval] at hsub
  exact hsub.congr_of_eventuallyEq heq

/-- For $0 \le z < 1$, 2-term `atanh` remainder satisfies
$0 \le \log\frac{1+z}{1-z} - 2(z + z^3/3) \le \frac{2 z^5}{5(1 - z^2)}$. -/
lemma atanh_two_term_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    0 ≤ Real.log ((1 + z) / (1 - z)) - 2 * (z + z ^ 3 / 3) ∧
    Real.log ((1 + z) / (1 - z)) - 2 * (z + z ^ 3 / 3) ≤ 2 * z ^ 5 / (5 * (1 - z ^ 2)) := by
  let f : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - 2 * (x + x ^ 3 / 3)
  have hf0 : f 0 = 0 := by simp [f]
  have hdf : ∀ x ∈ Set.Icc (0 : ℝ) z, HasDerivAt f (2 * x ^ 4 / (1 - x ^ 2)) x := by
    intro x hx
    have h1 := hasDerivAt_log_one_add_div_one_sub (z := x) (by linarith [hx.1]) (by linarith [hx.2, hz1])
    have hpow : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (3 * x ^ 2 * 1 / 3) x :=
      ((hasDerivAt_id' x).pow 3).div_const 3
    have hpoly : HasDerivAt (fun y : ℝ => 2 * (y + y ^ 3 / 3)) (2 * (1 + 3 * x ^ 2 * 1 / 3)) x :=
      ((hasDerivAt_id' x).fun_add hpow).const_mul 2
    have hsub := h1.fun_sub hpoly
    have hval : 2 / (1 - x ^ 2) - 2 * (1 + 3 * x ^ 2 * 1 / 3) = 2 * x ^ 4 / (1 - x ^ 2) := by
      have hne : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2, hz1]
      field_simp; ring
    rwa [hval] at hsub
  have hcont_f : ContinuousOn f (Set.Icc 0 z) :=
    fun x hx => (hdf x hx).continuousAt.continuousWithinAt
  have hlo : 0 ≤ f z := by
    have hmono : MonotoneOn f (Set.Icc 0 z) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z) hcont_f
      · intro x hx; rw [interior_Icc] at hx
        exact (hdf x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        rw [(hdf x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
        have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, hz1]
        positivity
    have h := hmono (Set.left_mem_Icc.mpr hz0) (Set.right_mem_Icc.mpr hz0) hz0
    rwa [hf0] at h
  have hhi : f z ≤ 2 * z ^ 5 / (5 * (1 - z ^ 2)) := by
    let C : ℝ := 2 / (5 * (1 - z ^ 2))
    let g_fn : ℝ → ℝ := fun x => C * x ^ 5 - f x
    have hg0 : g_fn 0 = 0 := by simp [g_fn, hf0]
    have hdg : ∀ x ∈ Set.Icc (0 : ℝ) z,
        HasDerivAt g_fn (5 * C * x ^ 4 - 2 * x ^ 4 / (1 - x ^ 2)) x := by
      intro x hx
      have h1 : HasDerivAt (fun y : ℝ => C * y ^ 5) (C * (5 * x ^ 4 * 1)) x :=
        ((hasDerivAt_id' x).pow 5).const_mul C
      have hsub := h1.fun_sub (hdf x hx)
      have hval : C * (5 * x ^ 4 * 1) - 2 * x ^ 4 / (1 - x ^ 2) =
          5 * C * x ^ 4 - 2 * x ^ 4 / (1 - x ^ 2) := by ring
      rwa [hval] at hsub
    have hmono : MonotoneOn g_fn (Set.Icc 0 z) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
        (fun x hx => (hdg x hx).continuousAt.continuousWithinAt)
      · intro x hx; rw [interior_Icc] at hx
        exact (hdg x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        rw [(hdg x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
        have hdenz : 0 < 1 - z ^ 2 := by nlinarith
        have hdenx : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, hz1]
        have h5C : 5 * C = 2 / (1 - z ^ 2) := by dsimp only [C]; field_simp
        rw [h5C]
        have hle : 2 / (1 - x ^ 2) ≤ 2 / (1 - z ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) hdenz (by nlinarith [hx.1, hx.2])
        have hx4 : 0 ≤ x ^ 4 := by positivity
        have : 2 * x ^ 4 / (1 - x ^ 2) = (2 / (1 - x ^ 2)) * x ^ 4 := by ring
        rw [this]
        nlinarith
    have h := hmono (Set.left_mem_Icc.mpr hz0) (Set.right_mem_Icc.mpr hz0) hz0
    rw [hg0] at h
    dsimp only [g_fn, C] at h
    have : 2 / (5 * (1 - z ^ 2)) * z ^ 5 = 2 * z ^ 5 / (5 * (1 - z ^ 2)) := by ring
    linarith
  exact ⟨hlo, hhi⟩

/-- Symmetric 2-term `atanh` bound for all `|z| < 1`. -/
lemma atanh_two_term_abs {z : ℝ} (hz : |z| < 1) :
    |Real.log ((1 + z) / (1 - z)) - 2 * (z + z ^ 3 / 3)| ≤
      2 * |z| ^ 5 / (5 * (1 - z ^ 2)) := by
  rcases le_total 0 z with hz0 | hz0
  · have hz1 : z < 1 := by rwa [abs_of_nonneg hz0] at hz
    obtain ⟨h1, h2⟩ := atanh_two_term_nonneg hz0 hz1
    rw [abs_of_nonneg h1, abs_of_nonneg hz0]
    exact h2
  · have hnz0 : 0 ≤ -z := by linarith
    have hnz1 : -z < 1 := by rwa [abs_of_nonpos hz0] at hz
    obtain ⟨h1, h2⟩ := atanh_two_term_nonneg hnz0 hnz1
    have hflip : Real.log ((1 + -z) / (1 - -z)) = -Real.log ((1 + z) / (1 - z)) := by
      have hp1 : (1 + z) / (1 - z) = ((1 + -z) / (1 - -z))⁻¹ := by
        have h1' : 1 + z ≠ 0 := by linarith
        have h2' : 1 - z ≠ 0 := by linarith
        field_simp; ring
      rw [hp1, Real.log_inv, neg_neg]
    rw [hflip] at h1 h2
    have hsym : (-z) ^ 2 = z ^ 2 := by ring
    have hsym3 : -Real.log ((1 + z) / (1 - z)) - 2 * (-z + (-z) ^ 3 / 3) =
        -(Real.log ((1 + z) / (1 - z)) - 2 * (z + z ^ 3 / 3)) := by ring
    rw [hsym3] at h1 h2
    rw [hsym] at h2
    rw [abs_of_nonpos hz0, abs_of_nonpos (by linarith)]
    exact h2

/-- For $0 \le z < 1$, 3-term `atanh` remainder satisfies
$0 \le \log\frac{1+z}{1-z} - 2(z + z^3/3 + z^5/5) \le \frac{2 z^7}{7(1 - z^2)}$. -/
lemma atanh_three_term_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    0 ≤ Real.log ((1 + z) / (1 - z)) - 2 * (z + z ^ 3 / 3 + z ^ 5 / 5) ∧
    Real.log ((1 + z) / (1 - z)) - 2 * (z + z ^ 3 / 3 + z ^ 5 / 5) ≤ 2 * z ^ 7 / (7 * (1 - z ^ 2)) := by
  let f : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - 2 * (x + x ^ 3 / 3 + x ^ 5 / 5)
  have hf0 : f 0 = 0 := by simp [f]
  have hdf : ∀ x ∈ Set.Icc (0 : ℝ) z, HasDerivAt f (2 * x ^ 6 / (1 - x ^ 2)) x := by
    intro x hx
    have h1 := hasDerivAt_log_one_add_div_one_sub (z := x) (by linarith [hx.1]) (by linarith [hx.2, hz1])
    have hp3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (3 * x ^ 2 * 1 / 3) x :=
      ((hasDerivAt_id' x).pow 3).div_const 3
    have hp5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (5 * x ^ 4 * 1 / 5) x :=
      ((hasDerivAt_id' x).pow 5).div_const 5
    have hpoly : HasDerivAt (fun y : ℝ => 2 * (y + y ^ 3 / 3 + y ^ 5 / 5))
        (2 * (1 + 3 * x ^ 2 * 1 / 3 + 5 * x ^ 4 * 1 / 5)) x :=
      (((hasDerivAt_id' x).fun_add hp3).fun_add hp5).const_mul 2
    have hsub := h1.fun_sub hpoly
    have hval : 2 / (1 - x ^ 2) - 2 * (1 + 3 * x ^ 2 * 1 / 3 + 5 * x ^ 4 * 1 / 5) =
        2 * x ^ 6 / (1 - x ^ 2) := by
      have hne : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2, hz1]
      field_simp; ring
    rwa [hval] at hsub
  have hlo : 0 ≤ f z := by
    have hmono : MonotoneOn f (Set.Icc 0 z) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
        (fun x hx => (hdf x hx).continuousAt.continuousWithinAt)
      · intro x hx; rw [interior_Icc] at hx
        exact (hdf x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        rw [(hdf x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
        have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, hz1]
        positivity
    have h := hmono (Set.left_mem_Icc.mpr hz0) (Set.right_mem_Icc.mpr hz0) hz0
    rwa [hf0] at h
  have hhi : f z ≤ 2 * z ^ 7 / (7 * (1 - z ^ 2)) := by
    let C : ℝ := 2 / (7 * (1 - z ^ 2))
    let g_fn : ℝ → ℝ := fun x => C * x ^ 7 - f x
    have hg0 : g_fn 0 = 0 := by simp [g_fn, hf0]
    have hdg : ∀ x ∈ Set.Icc (0 : ℝ) z,
        HasDerivAt g_fn (7 * C * x ^ 6 - 2 * x ^ 6 / (1 - x ^ 2)) x := by
      intro x hx
      have h1 : HasDerivAt (fun y : ℝ => C * y ^ 7) (C * (7 * x ^ 6 * 1)) x :=
        ((hasDerivAt_id' x).pow 7).const_mul C
      have hsub := h1.fun_sub (hdf x hx)
      have hval : C * (7 * x ^ 6 * 1) - 2 * x ^ 6 / (1 - x ^ 2) =
          7 * C * x ^ 6 - 2 * x ^ 6 / (1 - x ^ 2) := by ring
      rwa [hval] at hsub
    have hmono : MonotoneOn g_fn (Set.Icc 0 z) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
        (fun x hx => (hdg x hx).continuousAt.continuousWithinAt)
      · intro x hx; rw [interior_Icc] at hx
        exact (hdg x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        rw [(hdg x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
        have hdenz : 0 < 1 - z ^ 2 := by nlinarith
        have hdenx : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, hz1]
        have h7C : 7 * C = 2 / (1 - z ^ 2) := by dsimp only [C]; field_simp
        rw [h7C]
        have hle : 2 / (1 - x ^ 2) ≤ 2 / (1 - z ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) hdenz (by nlinarith [hx.1, hx.2])
        have hx6 : 0 ≤ x ^ 6 := by positivity
        have : 2 * x ^ 6 / (1 - x ^ 2) = (2 / (1 - x ^ 2)) * x ^ 6 := by ring
        rw [this]
        nlinarith
    have h := hmono (Set.left_mem_Icc.mpr hz0) (Set.right_mem_Icc.mpr hz0) hz0
    rw [hg0] at h
    dsimp only [g_fn, C] at h
    have : 2 / (7 * (1 - z ^ 2)) * z ^ 7 = 2 * z ^ 7 / (7 * (1 - z ^ 2)) := by ring
    linarith
  exact ⟨hlo, hhi⟩

/-! ### Self-Verification of the 65-Entry `logTbl` via Pure-Kernel `decide` -/

/-- Exact step enclosure for $S_2 \cdot \log((65 + k)/(64 + k))$ using 3-term `atanh` at $z = 1/(129 + 2k)$. -/
def tblStep (k : Nat) : Int × Int :=
  let m : Int := ((129 + 2 * k : Nat) : Int)
  let m3 := m * m * m
  let m5 := m3 * m * m
  let lo := divFloor (2 * S2) m + divFloor (2 * S2) (3 * m3) + divFloor (2 * S2) (5 * m5)
  let hi := divCeil (2 * S2) m + divCeil (2 * S2) (3 * m3) + divCeil (2 * S2) (5 * m5) + 1
  (lo, hi)

/-- Cumulative telescoping sum at scale $S_2 = 2^{48}$. -/
def tblCum : Nat → Int × Int
  | 0 => (0, 0)
  | k + 1 =>
    let (cLo, cHi) := tblCum k
    let (sLo, sHi) := tblStep k
    (cLo + sLo, cHi + sHi)

/-- Checks `logTbl k` encloses `tblCum k / 2^12` for all `0 ≤ k ≤ n`. -/
def checkLogTblAux : Nat → Bool
  | 0 =>
    let (lo, hi) := logTbl 0
    decide (lo == 0 && hi == 0)
  | k + 1 =>
    let (lo, hi) := logTbl (k + 1)
    let (cLo, cHi) := tblCum (k + 1)
    decide (lo * SHIFT12 <= cLo && cHi <= hi * SHIFT12) && checkLogTblAux k

private theorem h_logTbl_cert : checkLogTblAux 64 = true := by decide

private lemma tblStep_sound (k : Nat) :
    ((tblStep k).1 : ℝ) ≤ (S2 : ℝ) * Real.log ((65 + k : ℝ) / (64 + k : ℝ)) ∧
    (S2 : ℝ) * Real.log ((65 + k : ℝ) / (64 + k : ℝ)) ≤ ((tblStep k).2 : ℝ) := by
  let m : Int := ((129 + 2 * k : Nat) : Int)
  have hm_pos : (0 : Int) < m := by dsimp only [m]; omega
  have hmR_ge : (129 : ℝ) ≤ (m : ℝ) := by
    dsimp only [m]; push_cast; linarith
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by linarith
  let z : ℝ := 1 / (m : ℝ)
  have hz0 : 0 ≤ z := by positivity
  have hz_le : z ≤ 1 / 129 := one_div_le_one_div_of_le (by norm_num) hmR_ge
  have hz1 : z < 1 := by linarith
  have hratio : (1 + z) / (1 - z) = (65 + k : ℝ) / (64 + k : ℝ) := by
    have hmR_eq : (m : ℝ) = 129 + 2 * (k : ℝ) := by dsimp only [m]; push_cast; ring
    have h1mz : 1 - z ≠ 0 := by linarith
    have h64 : (64 + (k : ℝ)) ≠ 0 := by positivity
    have h128 : (128 + 2 * (k : ℝ)) ≠ 0 := by positivity
    dsimp only [z] at h1mz ⊢
    rw [hmR_eq] at h1mz ⊢
    have h1 : 1 - 1 / (129 + 2 * (k : ℝ)) = (128 + 2 * (k : ℝ)) / (129 + 2 * (k : ℝ)) := by
      field_simp; ring
    have h2 : 1 + 1 / (129 + 2 * (k : ℝ)) = (130 + 2 * (k : ℝ)) / (129 + 2 * (k : ℝ)) := by
      field_simp; ring
    rw [h1, h2]
    field_simp
    ring
  obtain ⟨hlo_a, hhi_a⟩ := atanh_three_term_nonneg hz0 hz1
  rw [hratio] at hlo_a hhi_a
  have hS2_pos : (0 : ℝ) < (S2 : ℝ) := by norm_num [S2]
  have hrem_le : (S2 : ℝ) * (2 * z ^ 7 / (7 * (1 - z ^ 2))) ≤ 1 := by
    have hz7 : z ^ 7 ≤ (1 / 129 : ℝ) ^ 7 := pow_le_pow_left₀ hz0 hz_le 7
    have hden : 1 - (1 / 129 : ℝ) ^ 2 ≤ 1 - z ^ 2 := by nlinarith
    have hquot : 2 * z ^ 7 / (7 * (1 - z ^ 2)) ≤
        2 * (1 / 129 : ℝ) ^ 7 / (7 * (1 - (1 / 129 : ℝ) ^ 2)) :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
    have hnum : (S2 : ℝ) * (2 * (1 / 129 : ℝ) ^ 7 / (7 * (1 - (1 / 129 : ℝ) ^ 2))) ≤ 1 := by
      norm_num [S2]
    nlinarith
  have hm3_pos : (0 : Int) < 3 * (m * m * m) := by positivity
  have hm5_pos : (0 : Int) < 5 * (m * m * m * m * m) := by positivity
  have ht1_lo := divFloor_le_div (a := 2 * S2) (b := m) hm_pos
  have ht3_lo := divFloor_le_div (a := 2 * S2) (b := 3 * (m * m * m)) hm3_pos
  have ht5_lo := divFloor_le_div (a := 2 * S2) (b := 5 * (m * m * m * m * m)) hm5_pos
  have ht1_hi := div_le_divCeil (a := 2 * S2) (b := m) hm_pos
  have ht3_hi := div_le_divCeil (a := 2 * S2) (b := 3 * (m * m * m)) hm3_pos
  have ht5_hi := div_le_divCeil (a := 2 * S2) (b := 5 * (m * m * m * m * m)) hm5_pos
  have hpoly_eq : (S2 : ℝ) * (2 * (z + z ^ 3 / 3 + z ^ 5 / 5)) =
      ((2 * S2 : Int) : ℝ) / (m : ℝ) +
      ((2 * S2 : Int) : ℝ) / ((3 * (m * m * m) : Int) : ℝ) +
      ((2 * S2 : Int) : ℝ) / ((5 * (m * m * m * m * m) : Int) : ℝ) := by
    dsimp only [z]; push_cast; field_simp
  have hlo_S2 : (S2 : ℝ) * (2 * (z + z ^ 3 / 3 + z ^ 5 / 5)) ≤
      (S2 : ℝ) * Real.log ((65 + k : ℝ) / (64 + k : ℝ)) := by nlinarith
  have hhi_S2 : (S2 : ℝ) * Real.log ((65 + k : ℝ) / (64 + k : ℝ)) ≤
      (S2 : ℝ) * (2 * (z + z ^ 3 / 3 + z ^ 5 / 5)) + 1 := by nlinarith
  have hstep_eq : tblStep k =
      (divFloor (2 * S2) m + divFloor (2 * S2) (3 * (m * m * m)) + divFloor (2 * S2) (5 * (m * m * m * m * m)),
       divCeil (2 * S2) m + divCeil (2 * S2) (3 * (m * m * m)) + divCeil (2 * S2) (5 * (m * m * m * m * m)) + 1) := rfl
  rw [hstep_eq]
  simp only [Int.cast_add, Int.cast_one]
  constructor <;> linarith

private lemma tblCum_sound (k : Nat) :
    ((tblCum k).1 : ℝ) ≤ (S2 : ℝ) * Real.log ((64 + k : ℝ) / 64) ∧
    (S2 : ℝ) * Real.log ((64 + k : ℝ) / 64) ≤ ((tblCum k).2 : ℝ) := by
  induction k with
  | zero => simp [tblCum]
  | succ n ih =>
    have hstep := tblStep_sound n
    have hlog_add : Real.log ((64 + (n + 1 : Nat) : ℝ) / 64) =
        Real.log ((64 + n : ℝ) / 64) + Real.log ((65 + n : ℝ) / (64 + n : ℝ)) := by
      have h1 : (64 + n : ℝ) / 64 ≠ 0 := by positivity
      have h2 : (65 + n : ℝ) / (64 + n : ℝ) ≠ 0 := by positivity
      rw [← Real.log_mul h1 h2]
      congr 1
      have h64 : (64 + (n : ℝ)) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [hlog_add, mul_add]
    simp only [tblCum]
    push_cast
    constructor <;> linarith [ih.1, ih.2, hstep.1, hstep.2]

private lemma checkLogTblAux_spec : ∀ n, checkLogTblAux n = true →
    ∀ k ≤ n, ((logTbl k).1 : ℝ) ≤ (S : ℝ) * Real.log ((64 + k : ℝ) / 64) ∧
             (S : ℝ) * Real.log ((64 + k : ℝ) / 64) ≤ ((logTbl k).2 : ℝ)
  | 0, h, k, hk => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp only [checkLogTblAux, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]
    norm_num
  | n + 1, h, k, hk => by
    simp only [checkLogTblAux, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact checkLogTblAux_spec n h.2 k (Nat.le_of_lt_succ hlt)
    · have hcum := tblCum_sound (n + 1)
      have hlo_int : ((logTbl (n + 1)).1 : ℝ) * (SHIFT12 : ℝ) ≤ ((tblCum (n + 1)).1 : ℝ) := by
        exact_mod_cast h.1.1
      have hhi_int : ((tblCum (n + 1)).2 : ℝ) ≤ ((logTbl (n + 1)).2 : ℝ) * (SHIFT12 : ℝ) := by
        exact_mod_cast h.1.2
      have hscale : (S2 : ℝ) = (S : ℝ) * (SHIFT12 : ℝ) := by norm_num [S, S2, SHIFT12]
      have hsh_pos : (0 : ℝ) < (SHIFT12 : ℝ) := by norm_num [SHIFT12]
      rw [hscale] at hcum
      constructor <;> nlinarith

/-- Soundness of the 65-entry `logTbl` table for all `0 ≤ j ≤ 64`. -/
theorem logTbl_sound {j : Nat} (hj : j ≤ 64) :
    ((logTbl j).1 : ℝ) ≤ (S : ℝ) * Real.log ((64 + j : ℝ) / 64) ∧
    (S : ℝ) * Real.log ((64 + j : ℝ) / 64) ≤ ((logTbl j).2 : ℝ) :=
  checkLogTblAux_spec 64 h_logTbl_cert j hj

/-- Soundness of the certified `LN2_LO`, `LN2_HI` constants. -/
theorem ln2_sound :
    (LN2_LO : ℝ) ≤ (S : ℝ) * Real.log 2 ∧ (S : ℝ) * Real.log 2 ≤ (LN2_HI : ℝ) := by
  have h := logTbl_sound (j := 64) (le_refl 64)
  have hval : (64 + (64 : Nat) : ℝ) / 64 = 2 := by norm_num
  rw [hval] at h
  have htbl : logTbl 64 = (LN2_LO, LN2_HI) := by decide
  rw [htbl] at h
  exact h

/-! ### Soundness of `scaleDown`, `scaleUp`, `logInt`, and `gInt` -/

private lemma scaleDownStep_spec {s e q : Nat} {st : Nat × Int} (hs : s = 2 ^ e)
    (ha : st.1 < q) (hq : q ≤ st.1 * 2 ^ (e + e)) :
    (scaleDownStep s e q st).1 < q ∧
    q ≤ (scaleDownStep s e q st).1 * 2 ^ e ∧
    (2 : ℝ) ^ (scaleDownStep s e q st).2 * (((scaleDownStep s e q st).1 : ℝ) / (q : ℝ)) =
      (2 : ℝ) ^ st.2 * ((st.1 : ℝ) / (q : ℝ)) := by
  unfold scaleDownStep
  subst hs
  split_ifs with hcond
  · refine ⟨hcond, ?_, ?_⟩
    · calc q ≤ st.1 * 2 ^ (e + e) := hq
        _ = st.1 * (2 ^ e * 2 ^ e) := by rw [pow_add]
        _ = st.1 * 2 ^ e * 2 ^ e := by ring
    · dsimp only
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      push_cast
      have h2 : (2 : ℝ) ^ e ≠ 0 := by positivity
      field_simp
  · exact ⟨ha, not_lt.mp hcond, rfl⟩

private lemma scaleUpStep_spec {s e p : Nat} {st : Nat × Int} (hs : s = 2 ^ e)
    (hb : st.1 ≤ p) (hp : p < st.1 * 2 ^ (e + e)) :
    (scaleUpStep s e p st).1 ≤ p ∧
    p < (scaleUpStep s e p st).1 * 2 ^ e ∧
    (2 : ℝ) ^ (scaleUpStep s e p st).2 * ((p : ℝ) / ((scaleUpStep s e p st).1 : ℝ)) =
      (2 : ℝ) ^ st.2 * ((p : ℝ) / (st.1 : ℝ)) := by
  unfold scaleUpStep
  subst hs
  split_ifs with hcond
  · refine ⟨hcond, ?_, ?_⟩
    · calc p < st.1 * 2 ^ (e + e) := hp
        _ = st.1 * (2 ^ e * 2 ^ e) := by rw [pow_add]
        _ = st.1 * 2 ^ e * 2 ^ e := by ring
    · dsimp only
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      push_cast
      have h2 : (2 : ℝ) ^ e ≠ 0 := by positivity
      field_simp
  · exact ⟨hb, not_le.mp hcond, rfl⟩

private lemma scaleDown_spec {p q : Nat} (hlt : p < q) (hrange : q ≤ p * 2 ^ 32) :
    q ≤ (scaleDown p q).1 ∧ (scaleDown p q).1 < 2 * q ∧
    (p : ℝ) / (q : ℝ) = (2 : ℝ) ^ (scaleDown p q).2 * (((scaleDown p q).1 : ℝ) / (q : ℝ)) := by
  unfold scaleDown
  have h1 := scaleDownStep_spec (s := 65536) (e := 16) (q := q) (st := (p, 0)) (by norm_num) hlt hrange
  set s1 := scaleDownStep 65536 16 q (p, 0)
  have h2 := scaleDownStep_spec (s := 256) (e := 8) (q := q) (st := s1) (by norm_num) h1.1 h1.2.1
  set s2 := scaleDownStep 256 8 q s1
  have h3 := scaleDownStep_spec (s := 16) (e := 4) (q := q) (st := s2) (by norm_num) h2.1 h2.2.1
  set s3 := scaleDownStep 16 4 q s2
  have h4 := scaleDownStep_spec (s := 4) (e := 2) (q := q) (st := s3) (by norm_num) h3.1 h3.2.1
  set s4 := scaleDownStep 4 2 q s3
  have h5 := scaleDownStep_spec (s := 2) (e := 1) (q := q) (st := s4) (by norm_num) h4.1 h4.2.1
  set s5 := scaleDownStep 2 1 q s4
  have heq5 : (2 : ℝ) ^ s5.2 * ((s5.1 : ℝ) / (q : ℝ)) = (p : ℝ) / (q : ℝ) := by
    rw [h5.2.2, h4.2.2, h3.2.2, h2.2.2, h1.2.2]; simp
  have hlt5 : s5.1 < q := h5.1
  change q ≤ (if s5.1 < q then (s5.1 * 2, s5.2 - 1) else s5).1 ∧
    (if s5.1 < q then (s5.1 * 2, s5.2 - 1) else s5).1 < 2 * q ∧
    (p : ℝ) / (q : ℝ) =
      (2 : ℝ) ^ (if s5.1 < q then (s5.1 * 2, s5.2 - 1) else s5).2 *
        (((if s5.1 < q then (s5.1 * 2, s5.2 - 1) else s5).1 : ℝ) / (q : ℝ))
  simp only [hlt5, ite_true]
  refine ⟨by simpa using h5.2.1, by omega, ?_⟩
  rw [← heq5, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  push_cast
  field_simp

private lemma scaleUp_spec {p q : Nat} (hle : q ≤ p) (hrange : p < q * 2 ^ 32) :
    (scaleUp p q).1 ≤ p ∧ p < 2 * (scaleUp p q).1 ∧
    (p : ℝ) / (q : ℝ) = (2 : ℝ) ^ (scaleUp p q).2 * ((p : ℝ) / ((scaleUp p q).1 : ℝ)) := by
  unfold scaleUp
  have h1 := scaleUpStep_spec (s := 65536) (e := 16) (p := p) (st := (q, 0)) (by norm_num) hle hrange
  set s1 := scaleUpStep 65536 16 p (q, 0)
  have h2 := scaleUpStep_spec (s := 256) (e := 8) (p := p) (st := s1) (by norm_num) h1.1 h1.2.1
  set s2 := scaleUpStep 256 8 p s1
  have h3 := scaleUpStep_spec (s := 16) (e := 4) (p := p) (st := s2) (by norm_num) h2.1 h2.2.1
  set s3 := scaleUpStep 16 4 p s2
  have h4 := scaleUpStep_spec (s := 4) (e := 2) (p := p) (st := s3) (by norm_num) h3.1 h3.2.1
  set s4 := scaleUpStep 4 2 p s3
  have h5 := scaleUpStep_spec (s := 2) (e := 1) (p := p) (st := s4) (by norm_num) h4.1 h4.2.1
  set s5 := scaleUpStep 2 1 p s4
  have heq5 : (2 : ℝ) ^ s5.2 * ((p : ℝ) / (s5.1 : ℝ)) = (p : ℝ) / (q : ℝ) := by
    rw [h5.2.2, h4.2.2, h3.2.2, h2.2.2, h1.2.2]; simp
  exact ⟨h5.1, by linarith [h5.2.1], heq5.symm⟩

/-- Soundness of `logIntCore` given `0 < q1 ≤ p1 < 2 * q1`. -/
private lemma logIntCore_sound {p1 q1 : Nat} {k : Int}
    (hq1_pos : 0 < q1) (hqp1 : q1 ≤ p1) (hp1_lt : p1 < 2 * q1) :
    ((logIntCore p1 q1 k).1 : ℝ) ≤ (S : ℝ) * Real.log ((2 : ℝ) ^ k * ((p1 : ℝ) / (q1 : ℝ))) ∧
    (S : ℝ) * Real.log ((2 : ℝ) ^ k * ((p1 : ℝ) / (q1 : ℝ))) ≤ ((logIntCore p1 q1 k).2 : ℝ) := by
  set j : Nat := ((p1 - q1) * 128 + q1) / (2 * q1)
  have hj_le : j ≤ 64 := by
    dsimp only [j]
    have hnum_lt : (p1 - q1) * 128 + q1 < 65 * (2 * q1) := by omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * q1)).mpr hnum_lt)
  set num : Int := ((64 * p1 : Nat) : Int) - (((64 + j) * q1 : Nat) : Int)
  set den : Int := ((64 * p1 + (64 + j) * q1 : Nat) : Int)
  have hden_pos : (0 : Int) < den := by dsimp only [den]; omega
  have hden_ge : 128 * (q1 : ℝ) ≤ (den : ℝ) := by
    dsimp only [den]; push_cast
    have h1 : (q1 : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast hqp1
    have h2 : (0 : ℝ) ≤ (j : ℝ) := by positivity
    nlinarith
  have hnum_abs : |(num : ℝ)| ≤ (q1 : ℝ) / 2 := by
    have hj_lo : 2 * q1 * j ≤ (p1 - q1) * 128 + q1 := by
      dsimp only [j]; exact Nat.mul_div_le _ _
    have hj_hi : (p1 - q1) * 128 + q1 < 2 * q1 * (j + 1) := by
      dsimp only [j]
      have := Nat.lt_mul_div_succ ((p1 - q1) * 128 + q1) (by omega : 0 < 2 * q1)
      linarith
    have h1 : (2 * q1 * j : ℝ) ≤ ((p1 - q1 : Nat) : ℝ) * 128 + (q1 : ℝ) := by exact_mod_cast hj_lo
    have h2 : ((p1 - q1 : Nat) : ℝ) * 128 + (q1 : ℝ) < (2 * q1 * (j + 1) : ℝ) := by exact_mod_cast hj_hi
    have hsub : ((p1 - q1 : Nat) : ℝ) = (p1 : ℝ) - (q1 : ℝ) := Nat.cast_sub hqp1
    rw [hsub] at h1 h2
    dsimp only [num]; push_cast
    rw [abs_le]
    constructor <;> linarith
  let z : ℝ := (num : ℝ) / (den : ℝ)
  have hdenR_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
  have hz_abs : |z| ≤ 1 / 256 := by
    dsimp only [z]
    rw [abs_div, abs_of_pos hdenR_pos, div_le_iff₀ hdenR_pos]
    have hq1R_pos : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1_pos
    nlinarith
  have hz_lt1 : |z| < 1 := by linarith
  have hlog_decomp : Real.log ((2 : ℝ) ^ k * ((p1 : ℝ) / (q1 : ℝ))) =
      (k : ℝ) * Real.log 2 + Real.log ((64 + j : ℝ) / 64) + Real.log ((1 + z) / (1 - z)) := by
    have hp1R : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast (lt_of_lt_of_le hq1_pos hqp1)
    have hq1R : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1_pos
    have hpow_ne : (2 : ℝ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
    have hdiv_ne : (p1 : ℝ) / (q1 : ℝ) ≠ 0 := ne_of_gt (div_pos hp1R hq1R)
    rw [Real.log_mul hpow_ne hdiv_ne, Real.log_zpow]
    have h1z_ratio : (1 + z) / (1 - z) = (64 * (p1 : ℝ)) / ((64 + (j : ℝ)) * (q1 : ℝ)) := by
      dsimp only [z, num, den]; push_cast
      have hden_ne : 64 * (p1 : ℝ) + (64 + (j : ℝ)) * (q1 : ℝ) ≠ 0 := by positivity
      have h1mz_ne : 1 - (64 * (p1 : ℝ) - (64 + (j : ℝ)) * (q1 : ℝ)) /
          (64 * (p1 : ℝ) + (64 + (j : ℝ)) * (q1 : ℝ)) ≠ 0 := by
        have : 1 - (64 * (p1 : ℝ) - (64 + (j : ℝ)) * (q1 : ℝ)) /
            (64 * (p1 : ℝ) + (64 + (j : ℝ)) * (q1 : ℝ)) =
            2 * ((64 + (j : ℝ)) * (q1 : ℝ)) / (64 * (p1 : ℝ) + (64 + (j : ℝ)) * (q1 : ℝ)) := by
          field_simp; ring
        rw [this]; positivity
      field_simp
      ring
    have hprod_id : (p1 : ℝ) / (q1 : ℝ) = ((64 + (j : ℝ)) / 64) * ((1 + z) / (1 - z)) := by
      rw [h1z_ratio]; field_simp
    have h1z_pos : 0 < (1 + z) / (1 - z) := by rw [h1z_ratio]; positivity
    rw [hprod_id, Real.log_mul (by positivity) (ne_of_gt h1z_pos)]
    ring
  set z0 : Int := (num * S) / den
  set z3 : Int := (z0 * z0 * z0) / (3 * S * S)
  set uLo : Int := 2 * z0 + 2 * z3 - 6
  set uHi : Int := 2 * z0 + 2 * z3 + 8
  have hS_pos : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hz0_lo : (z0 : ℝ) ≤ (S : ℝ) * z := by
    have h := divFloor_le_div (a := num * S) (b := den) hden_pos
    dsimp only [divFloor] at h
    dsimp only [z0, z]
    push_cast at h
    have : (num : ℝ) * (S : ℝ) / (den : ℝ) = (S : ℝ) * ((num : ℝ) / (den : ℝ)) := by ring
    linarith
  have hz0_hi : (S : ℝ) * z < (z0 : ℝ) + 1 := by
    have h := div_lt_divFloor_add_one (a := num * S) (b := den) hden_pos
    dsimp only [divFloor] at h
    dsimp only [z0, z]
    push_cast at h
    have : (num : ℝ) * (S : ℝ) / (den : ℝ) = (S : ℝ) * ((num : ℝ) / (den : ℝ)) := by ring
    linarith
  have hz0_abs : |(z0 : ℝ)| ≤ (S : ℝ) / 200 := by
    have hSz : |(S : ℝ) * z| ≤ (S : ℝ) / 256 := by
      rw [abs_mul, abs_of_pos hS_pos]; nlinarith
    rw [abs_le] at hSz ⊢
    constructor <;> linarith [show (1 : ℝ) ≤ (S : ℝ) / 200 - (S : ℝ) / 256 by norm_num [S]]
  have h3S2_pos : (0 : Int) < 3 * S * S := by norm_num [S]
  have hz3_lo : (z3 : ℝ) ≤ (z0 : ℝ) ^ 3 / (3 * (S : ℝ) ^ 2) := by
    have h := divFloor_le_div (a := z0 * z0 * z0) (b := 3 * S * S) h3S2_pos
    dsimp only [divFloor] at h
    dsimp only [z3]
    push_cast at h
    have heq : (z0 : ℝ) * (z0 : ℝ) * (z0 : ℝ) / (3 * (S : ℝ) * (S : ℝ)) =
        (z0 : ℝ) ^ 3 / (3 * (S : ℝ) ^ 2) := by ring
    linarith
  have hz3_hi : (z0 : ℝ) ^ 3 / (3 * (S : ℝ) ^ 2) < (z3 : ℝ) + 1 := by
    have h := div_lt_divFloor_add_one (a := z0 * z0 * z0) (b := 3 * S * S) h3S2_pos
    dsimp only [divFloor] at h
    dsimp only [z3]
    push_cast at h
    have heq : (z0 : ℝ) * (z0 : ℝ) * (z0 : ℝ) / (3 * (S : ℝ) * (S : ℝ)) =
        (z0 : ℝ) ^ 3 / (3 * (S : ℝ) ^ 2) := by ring
    linarith
  have hcube_diff : |(S : ℝ) * (z ^ 3 / 3) - (z0 : ℝ) ^ 3 / (3 * (S : ℝ) ^ 2)| ≤ 1 := by
    let δ : ℝ := (S : ℝ) * z - (z0 : ℝ)
    have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
    have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith
    have hident : (S : ℝ) * (z ^ 3 / 3) - (z0 : ℝ) ^ 3 / (3 * (S : ℝ) ^ 2) =
        δ * (3 * (z0 : ℝ) ^ 2 + 3 * (z0 : ℝ) * δ + δ ^ 2) / (3 * (S : ℝ) ^ 2) := by
      dsimp only [δ]; field_simp; ring
    rw [hident, abs_div, abs_of_pos (by positivity : 0 < 3 * (S : ℝ) ^ 2),
        div_le_one (by positivity : 0 < 3 * (S : ℝ) ^ 2)]
    rw [abs_mul, abs_of_nonneg hδ0]
    have hz0_sq : (z0 : ℝ) ^ 2 ≤ ((S : ℝ) / 200) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (z0 : ℝ)]) hz0_abs
    have htr : |3 * (z0 : ℝ) ^ 2 + 3 * (z0 : ℝ) * δ + δ ^ 2| ≤ 3 * (S : ℝ) ^ 2 := by
      rw [abs_le]
      have hz0_bd := abs_le.mp hz0_abs
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by norm_num [S]
      constructor <;> nlinarith
    nlinarith [abs_nonneg (3 * (z0 : ℝ) ^ 2 + 3 * (z0 : ℝ) * δ + δ ^ 2)]
  have hrem_S : (S : ℝ) * |Real.log ((1 + z) / (1 - z)) - 2 * (z + z ^ 3 / 3)| ≤ 1 := by
    have hat := atanh_two_term_abs hz_lt1
    have hz5 : |z| ^ 5 ≤ (1 / 256 : ℝ) ^ 5 := pow_le_pow_left₀ (abs_nonneg z) hz_abs 5
    have hden5 : 1 - (1 / 256 : ℝ) ^ 2 ≤ 1 - z ^ 2 := by
      have : z ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg z]) hz_abs
      linarith
    have hq5 : 2 * |z| ^ 5 / (5 * (1 - z ^ 2)) ≤
        2 * (1 / 256 : ℝ) ^ 5 / (5 * (1 - (1 / 256 : ℝ) ^ 2)) :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
    have hnum5 : (S : ℝ) * (2 * (1 / 256 : ℝ) ^ 5 / (5 * (1 - (1 / 256 : ℝ) ^ 2))) ≤ 1 := by
      norm_num [S]
    nlinarith
  have hu_bounds : (uLo : ℝ) ≤ (S : ℝ) * Real.log ((1 + z) / (1 - z)) ∧
      (S : ℝ) * Real.log ((1 + z) / (1 - z)) ≤ (uHi : ℝ) := by
    have hrem_abs := abs_le.mp (by rwa [← abs_of_pos hS_pos, ← abs_mul] at hrem_S)
    have hcd_abs := abs_le.mp hcube_diff
    dsimp only [uLo, uHi]; push_cast
    constructor <;> linarith
  have htbl := logTbl_sound hj_le
  have hln2 := ln2_sound
  have hcore : logIntCore p1 q1 k =
      if k ≥ 0 then ((logTbl j).1 + k * LN2_LO + uLo, (logTbl j).2 + k * LN2_HI + uHi)
      else ((logTbl j).1 + k * LN2_HI + uLo, (logTbl j).2 + k * LN2_LO + uHi) := rfl
  rw [hlog_decomp, hcore]
  generalize logTbl j = tbl at htbl ⊢
  split_ifs with hk0
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    have hmul_lo := mul_le_mul_of_nonneg_left hln2.1 hkR
    have hmul_hi := mul_le_mul_of_nonneg_left hln2.2 hkR
    simp only [Int.cast_add, Int.cast_mul]
    constructor <;> linarith [htbl.1, htbl.2, hu_bounds.1, hu_bounds.2, hmul_lo, hmul_hi]
  · have hkR : (0 : ℝ) ≤ -(k : ℝ) := by
      have : k ≤ 0 := le_of_lt (not_le.mp hk0)
      have : (k : ℝ) ≤ 0 := by exact_mod_cast this
      linarith
    have hmul_lo := mul_le_mul_of_nonneg_left hln2.2 hkR
    have hmul_hi := mul_le_mul_of_nonneg_left hln2.1 hkR
    simp only [Int.cast_add, Int.cast_mul]
    constructor <;> linarith [htbl.1, htbl.2, hu_bounds.1, hu_bounds.2, hmul_lo, hmul_hi]

/-- **Main Soundness Theorem for `logInt`**:
For all positive `p, q : Nat` with `2^-32 ≤ p / q < 2^32`, `logInt p q` rigorously encloses
`S * Real.log (p / q)`. -/
theorem logInt_sound {p q : Nat} (hq : 0 < q)
    (hlo_r : q ≤ p * 2 ^ 32) (hhi_r : p < q * 2 ^ 32) :
    ((logInt p q).1 : ℝ) ≤ (S : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) ∧
    (S : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) ≤ ((logInt p q).2 : ℝ) := by
  unfold logInt
  split_ifs with hlt
  · have hs := scaleDown_spec hlt hlo_r
    rw [hs.2.2]
    exact logIntCore_sound hq hs.1 hs.2.1
  · have hs := scaleUp_spec (not_lt.mp hlt) hhi_r
    have hq1_pos : 0 < (scaleUp p q).1 := by
      have := hs.2.1
      omega
    rw [hs.2.2]
    exact logIntCore_sound hq1_pos hs.1 hs.2.1

/-- Soundness of `gFromLog`: encloses `S * g(d / D)` given `lLo ≤ S * log(d / D) ≤ lHi`. -/
lemma gFromLog_sound {d : Nat} {D : Int} {lLo lHi : Int} (hD : 0 < D)
    (hlog : d ≠ 0 → (lLo : ℝ) ≤ (S : ℝ) * Real.log ((d : ℝ) / (D : ℝ)) ∧
                    (S : ℝ) * Real.log ((d : ℝ) / (D : ℝ)) ≤ (lHi : ℝ)) :
    ((gFromLog d D lLo lHi).1 : ℝ) ≤ (S : ℝ) * g ((d : ℝ) / (D : ℝ)) ∧
    (S : ℝ) * g ((d : ℝ) / (D : ℝ)) ≤ ((gFromLog d D lLo lHi).2 : ℝ) := by
  unfold gFromLog
  by_cases hd0 : d = 0
  · subst hd0; simp [g]
  · simp only [beq_iff_eq, hd0, ite_false]
    have hl := hlog hd0
    have hdR : (0 : ℝ) ≤ (d : ℝ) := by positivity
    have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hlo := divFloor_le_div (a := (d : Int) * (lLo - S)) (b := D) hD
    have hhi := div_le_divCeil (a := (d : Int) * (lHi - S)) (b := D) hD
    push_cast at hlo hhi
    have hg_eq : (S : ℝ) * g ((d : ℝ) / (D : ℝ)) =
        (d : ℝ) * ((S : ℝ) * Real.log ((d : ℝ) / (D : ℝ)) - (S : ℝ)) / (D : ℝ) := by
      unfold g; field_simp
    rw [hg_eq]
    constructor
    · exact le_trans hlo (div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hDR))
    · exact le_trans (div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hDR)) hhi

/-- Soundness of `gInt d D` for `d < D * 2^32` and `D ≤ d * 2^32` (or `d = 0`). -/
lemma gInt_sound {d D : Nat} (hD : 0 < D)
    (hrange : d ≠ 0 → D ≤ d * 2 ^ 32 ∧ d < D * 2 ^ 32) :
    ((gInt d D).1 : ℝ) ≤ (S : ℝ) * g ((d : ℝ) / (D : ℝ)) ∧
    (S : ℝ) * g ((d : ℝ) / (D : ℝ)) ≤ ((gInt d D).2 : ℝ) := by
  unfold gInt
  by_cases hd0 : d = 0
  · subst hd0; simp [g]
  · simp only [beq_iff_eq, hd0, ite_false]
    have hDint : (0 : Int) < (D : Int) := by omega
    have hr := hrange hd0
    have h := gFromLog_sound (d := d) (D := (D : Int))
      (lLo := (logInt d D).1) (lHi := (logInt d D).2) hDint
      (fun _ => by
        simpa using logInt_sound hD hr.1 hr.2)
    simpa using h

end Erdos1038.LogBounds

