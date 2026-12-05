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

public import Erdos1038LowerBound.LogBounds
public import Erdos1038LowerBound.Sweep
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pure-Kernel Cell Evaluator, Soundness Bridge, and Box-Split Combinators

Defines the pure-`Int` cell evaluator `checkCell` and chain verifier `checkCells` at fixed
coordinate grid scale $Q = 1000 \cdot 2^{17} = 131{,}072{,}000$ and fixed-point scale
$S = 2^{36}$, proves 100% rigorous mathematical soundness (`leaf_contradiction`) bridging
pure-kernel `by decide` cell certificates to `Sweep.sweep_contradiction`, and provides the
exact box-splitting and infeasibility combinators used by the Stage 1 and Stage 2 trees.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.Sweep Erdos1038.LogBounds

namespace Erdos1038.CellEval

/-- Unified coordinate grid denominator $Q = 1000 \cdot 2^{17} = 131{,}072{,}000$. -/
def Q_nat : Nat := 131072000
def Q2_nat : Nat := 262144000
def Q : Int := 131072000
def Q2 : Int := 262144000

/-- Parameters of a single Stage-1 or Stage-2 leaf certificate (all coordinates at scale `1/Q`,
    all weights raw nonnegative integers). -/
structure LeafParams where
  m0i : Int
  bL : Int
  bR : Int
  RL : Int
  RR : Int
  sL : Int
  sR : Int
  w1 : Int
  w2 : Int
  w3 : Int
  blocks : List (Int × Int × Int)

/-- Pure-`Bool` check of block contiguity, strict edge ordering, `e_0 ≥ bR`, `e_last = Q`,
    and nondecreasing nonnegative `ρ`. -/
def checkBlocksTail (prevV prevRho : Int) : List (Int × Int × Int) → Bool
  | [] => prevV == Q
  | (u, v, rho) :: rest =>
    decide (u == prevV && u < v && prevRho <= rho) && checkBlocksTail v rho rest

def checkBlocks (bR : Int) : List (Int × Int × Int) → Bool
  | [] => true
  | (u, v, rho) :: rest =>
    decide (bR <= u && u < v && 0 <= rho) && checkBlocksTail v rho rest

/-- Pure-`Bool` header check for `LeafParams`. -/
def checkLeafHeader (p : LeafParams) : Bool :=
  decide (Q <= p.m0i && p.m0i <= 2 * Q &&
    0 <= p.bL && p.bL <= p.bR && p.bR <= Q &&
    0 <= p.RL && p.RL <= p.RR && p.RR <= Q &&
    0 <= p.sL && p.sL <= p.sR && p.sR <= Q &&
    0 <= p.w1 && 0 <= p.w2 && 0 <= p.w3) &&
  checkBlocks p.bR p.blocks

/-- Pure-`Int` evaluation of block integral affine upper bound `A_hi + Bt * (t - tm)` on `[tL, tR]`,
    reusing edge logarithms across adjacent outside blocks. -/
def evalBlocks (tL tR t2 dt : Int) :
    List (Int × Int × Int) → Option (Int × Int × Int) → Int → Int → Int → Bool × Int × Int × Int
  | [], _, A_hi, Bt_lo, Bt_hi => (true, A_hi, Bt_lo, Bt_hi)
  | (u, v, rho) :: rest, prev, A_hi, Bt_lo, Bt_hi =>
    if rho == 0 then
      evalBlocks tL tR t2 dt rest none A_hi Bt_lo Bt_hi
    else if tR <= u then
      let du := (2 * u - t2).toNat
      let dv := (2 * v - t2).toNat
      let (luLo, luHi) := match prev with
        | some (pe, plo, phi) => if pe == u then (plo, phi) else logInt du Q2_nat
        | none => logInt du Q2_nat
      let (lvLo, lvHi) := logInt dv Q2_nat
      let (guLo, _) := gFromLog du Q2 luLo luHi
      let (_, gvHi) := gFromLog dv Q2 lvLo lvHi
      evalBlocks tL tR t2 dt rest (some (v, lvLo, lvHi))
        (A_hi + rho * (gvHi - guLo)) (Bt_lo + rho * (luLo - lvHi)) (Bt_hi + rho * (luHi - lvLo))
    else if tL >= v then
      let du := (t2 - 2 * u).toNat
      let dv := (t2 - 2 * v).toNat
      let (luLo, luHi) := match prev with
        | some (pe, plo, phi) => if pe == u then (plo, phi) else logInt du Q2_nat
        | none => logInt du Q2_nat
      let (lvLo, lvHi) := logInt dv Q2_nat
      let (_, guHi) := gFromLog du Q2 luLo luHi
      let (gvLo, _) := gFromLog dv Q2 lvLo lvHi
      evalBlocks tL tR t2 dt rest (some (v, lvLo, lvHi))
        (A_hi + rho * (guHi - gvLo)) (Bt_lo + rho * (luLo - lvHi)) (Bt_hi + rho * (luHi - lvLo))
    else if u <= tL && tR <= v then
      let (g1Lo, g1Hi) := gInt (tL - u).toNat Q_nat
      let (g2Lo, g2Hi) := gInt (v - tL).toNat Q_nat
      let (g3Lo, g3Hi) := gInt (tR - u).toNat Q_nat
      let (g4Lo, g4Hi) := gInt (v - tR).toNat Q_nat
      let vLLo := g1Lo + g2Lo
      let vLHi := g1Hi + g2Hi
      let vRLo := g3Lo + g4Lo
      let vRHi := g3Hi + g4Hi
      evalBlocks tL tR t2 dt rest none
        (A_hi + divCeil (rho * (vLHi + vRHi)) 2)
        (Bt_lo + divFloor (rho * Q * (vRLo - vLHi)) dt)
        (Bt_hi + divCeil (rho * Q * (vRHi - vLLo)) dt)
    else
      (false, 0, 0, 0)

/-- Integer penalty lookup matching `Sweep.findPenReal`. -/
def findPen (t_hi : Int) : List (Int × Int × Int) → Int
  | [] => 0
  | (_, v, rho) :: rest => if t_hi <= v || rest.isEmpty then 2 * rho else findPen t_hi rest

/-- Cell-level upper bound on the Lemma 3 penalty coefficient. -/
def getPen (p : LeafParams) (tR : Int) : Int :=
  match p.blocks with
  | [] => 0
  | (e0, _, _) :: _ =>
    if p.sR > 0 && tR > p.bL then
      let t_hi := if tR + p.sR >= Q then Q else tR + p.sR
      if t_hi > e0 then findPen t_hi p.blocks else 0
    else 0

/-! ### Modular Point-Weight Steps for Method 1 (Monotone) & Method 2 (Coupled) -/

def stepW1Mono (w1 tL tR t2 a_max : Int) : Bool × Int × Int × Int :=
  if w1 == 0 then (true, 0, 0, 0)
  else if tL + a_max <= 0 then
    if tR + a_max <= 0 then (false, 0, 0, 0)
    else (true, w1 * (logInt (tR + a_max).toNat Q_nat).2, 0, 0)
  else
    let y0 := t2 + 2 * a_max
    if y0 <= 0 then (false, 0, 0, 0)
    else
      (true, w1 * (logInt y0.toNat Q2_nat).2,
       divFloor (w1 * Q2 * S) y0, divCeil (w1 * Q2 * S) y0)

def stepW2Mono (w2 bL bR tL tR t2 : Int) : Bool × Int × Int × Int :=
  if w2 == 0 then (true, 0, 0, 0)
  else if tR <= bL && 2 * bR - t2 > 0 then
    let y0 := 2 * bR - t2
    (true, w2 * (logInt y0.toNat Q2_nat).2,
     -divCeil (w2 * Q2 * S) y0, -divFloor (w2 * Q2 * S) y0)
  else if tL >= bR && t2 - 2 * bL > 0 then
    let y0 := t2 - 2 * bL
    (true, w2 * (logInt y0.toNat Q2_nat).2,
     divFloor (w2 * Q2 * S) y0, divCeil (w2 * Q2 * S) y0)
  else
    let d1 := tR - bL
    let d2 := bR - tL
    let dm := if d1 >= d2 then d1 else d2
    if dm <= 0 then (false, 0, 0, 0)
    else (true, w2 * (logInt dm.toNat Q_nat).2, 0, 0)

def stepW3Mono (w3 RR tL tR t2 : Int) : Bool × Int × Int × Int :=
  if w3 == 0 then (true, 0, 0, 0)
  else if Q + RR - tR <= 0 then
    if Q + RR - tL <= 0 then (false, 0, 0, 0)
    else (true, w3 * (logInt (Q + RR - tL).toNat Q_nat).2, 0, 0)
  else
    let y0 := Q2 + 2 * RR - t2
    if y0 <= 0 then (false, 0, 0, 0)
    else
      (true, w3 * (logInt y0.toNat Q2_nat).2,
       -divCeil (w3 * Q2 * S) y0, -divFloor (w3 * Q2 * S) y0)

def stepW1Coup (w1 t2 am2 : Int) : Bool × Int × Int × Int :=
  if w1 == 0 then (true, 0, 0, 0)
  else
    let y0 := t2 + am2
    if y0 <= 0 then (false, 0, 0, 0)
    else
      (true, w1 * (logInt y0.toNat Q2_nat).2,
       divFloor (w1 * Q2 * S) y0, divCeil (w1 * Q2 * S) y0)

def stepW2Coup (w2 bL bR b2 tL tR t2 : Int) : Bool × Int × Int × Int × Int × Int :=
  if w2 == 0 then (true, 0, 0, 0, 0, 0)
  else if tR <= bL && b2 - t2 > 0 then
    let y0 := b2 - t2
    let iL := divFloor (w2 * Q2 * S) y0
    let iH := divCeil (w2 * Q2 * S) y0
    (true, w2 * (logInt y0.toNat Q2_nat).2, -iH, -iL, iL, iH)
  else if tL >= bR && t2 - b2 > 0 then
    let y0 := t2 - b2
    let iL := divFloor (w2 * Q2 * S) y0
    let iH := divCeil (w2 * Q2 * S) y0
    (true, w2 * (logInt y0.toNat Q2_nat).2, iL, iH, -iH, -iL)
  else
    let d1 := tR - bL
    let d2 := bR - tL
    let dm := if d1 >= d2 then d1 else d2
    if dm <= 0 then (false, 0, 0, 0, 0, 0)
    else (true, w2 * (logInt dm.toNat Q_nat).2, 0, 0, 0, 0)

def stepW3Coup (w3 R2 t2 : Int) : Bool × Int × Int × Int :=
  if w3 == 0 then (true, 0, 0, 0)
  else
    let y0 := Q2 + R2 - t2
    if y0 <= 0 then (false, 0, 0, 0)
    else
      (true, w3 * (logInt y0.toNat Q2_nat).2,
       divFloor (w3 * Q2 * S) y0, divCeil (w3 * Q2 * S) y0)

/-- Method 1 (decoupled monotone) cell check given block output `(A_hi, Bt_lo, Bt_hi)` and `pen`. -/
def checkCellMono (p : LeafParams) (tL tR t2 dt A_hi Bt_lo Bt_hi pen : Int) : Bool :=
  let a_max := p.m0i - p.bL - p.RL - p.sL
  let (ok1, dA1, dBtL1, dBtH1) := stepW1Mono p.w1 tL tR t2 a_max
  if !ok1 then false else
  let (ok2, dA2, dBtL2, dBtH2) := stepW2Mono p.w2 p.bL p.bR tL tR t2
  if !ok2 then false else
  let (ok3, dA3, dBtL3, dBtH3) := stepW3Mono p.w3 p.RR tL tR t2
  if !ok3 then false else
  let A1 := A_hi + divCeil (pen * p.sR * S) Q + dA1 + dA2 + dA3
  let BtL := Bt_lo + dBtL1 + dBtL2 + dBtL3
  let BtH := Bt_hi + dBtH1 + dBtH2 + dBtH3
  decide (A1 * Q2 + absMax BtL BtH * dt < 0)

/-- Method 2 (coupled tangent) cell check given block output `(A_hi, Bt_lo, Bt_hi)` and `pen`. -/
def checkCellCoup (p : LeafParams) (tL tR t2 dt A_hi Bt_lo Bt_hi pen : Int) : Bool :=
  let b2 := p.bL + p.bR
  let db := p.bR - p.bL
  let R2 := p.RL + p.RR
  let dR := p.RR - p.RL
  let s2 := p.sL + p.sR
  let ds := p.sR - p.sL
  let am2 := 2 * p.m0i - b2 - R2 - s2
  let (ok1, dA1, i1L, i1H) := stepW1Coup p.w1 t2 am2
  if !ok1 then false else
  let (ok2, dA2, dBtL2, dBtH2, dBbL2, dBbH2) := stepW2Coup p.w2 p.bL p.bR b2 tL tR t2
  if !ok2 then false else
  let (ok3, dA3, i3L, i3H) := stepW3Coup p.w3 R2 t2
  if !ok3 then false else
  let A2 := A_hi + divCeil (pen * s2 * S) Q2 + dA1 + dA2 + dA3
  let BtL := Bt_lo + i1L + dBtL2 - i3H
  let BtH := Bt_hi + i1H + dBtH2 - i3L
  let BbL := -i1H + dBbL2
  let BbH := -i1L + dBbH2
  let BRL := -i1H + i3L
  let BRH := -i1L + i3H
  let BsL := pen * S - i1H
  let BsH := pen * S - i1L
  decide (A2 * Q2 + absMax BtL BtH * dt + absMax BbL BbH * db +
    absMax BRL BRH * dR + absMax BsL BsH * ds < 0)

/-- Pure-`Int` cell verification using Method 1 (`useCoup = false`) or Method 2 (`useCoup = true`). -/
def checkCell (p : LeafParams) (tL tR : Int) (useCoup : Bool) : Bool :=
  if !(-Q <= tL && tL < tR && tR <= Q) then false else
  let t2 := tL + tR
  let dt := tR - tL
  let (okB, A_hi, Bt_lo, Bt_hi) := evalBlocks tL tR t2 dt p.blocks none 0 0 0
  if !okB then false else
  let pen := getPen p tR
  if !useCoup then checkCellMono p tL tR t2 dt A_hi Bt_lo Bt_hi pen
  else checkCellCoup p tL tR t2 dt A_hi Bt_lo Bt_hi pen

/-- Verifies a contiguous sequence of cells from `cur` to `target`. -/
def checkCells (p : LeafParams) : Int → List (Int × Bool) → Int → Bool
  | cur, [], target => cur == target
  | cur, (tR, useC) :: rest, target => checkCell p cur tR useC && checkCells p tR rest target

/-! ### Real Interpretation & Soundness Proofs -/

/-- Converts integer blocks `(u, v, rho)` at grid scale `Q` to real blocks `(u/Q, v/Q, rho)`. -/
noncomputable def blocksToReal (blks : List (Int × Int × Int)) : List (ℝ × ℝ × ℝ) :=
  blks.map fun (u, v, rho) => ((u : ℝ) / (Q : ℝ), (v : ℝ) / (Q : ℝ), (rho : ℝ))

private lemma Q_pos : (0 : ℝ) < (Q : ℝ) := by norm_num [Q]
private lemma Q2_pos : (0 : ℝ) < (Q2 : ℝ) := by norm_num [Q2]
private lemma Q2_eq : (Q2 : ℝ) = 2 * (Q : ℝ) := by norm_num [Q, Q2]
private lemma S_pos : (0 : ℝ) < (S : ℝ) := by norm_num [S]

private lemma logInt_Q_sound {y : Int} (hy0 : 0 < y) (hy_hi : y ≤ 10 * Q) :
    ((logInt y.toNat Q_nat).1 : ℝ) ≤ (S : ℝ) * Real.log ((y : ℝ) / (Q : ℝ)) ∧
    (S : ℝ) * Real.log ((y : ℝ) / (Q : ℝ)) ≤ ((logInt y.toNat Q_nat).2 : ℝ) := by
  have hy_nat : (y.toNat : ℝ) = (y : ℝ) := by
    have : (y.toNat : Int) = y := Int.toNat_of_nonneg (le_of_lt hy0)
    exact_mod_cast this
  have hQ_eq : (Q_nat : ℝ) = (Q : ℝ) := by norm_num [Q_nat, Q]
  rw [← hy_nat, ← hQ_eq]
  apply logInt_sound (by decide : 0 < Q_nat)
  · dsimp only [Q_nat]; omega
  · dsimp only [Q_nat, Q] at hy_hi ⊢; omega

private lemma logInt_Q2_sound {y : Int} (hy0 : 0 < y) (hy_hi : y ≤ 20 * Q) :
    ((logInt y.toNat Q2_nat).1 : ℝ) ≤ (S : ℝ) * Real.log ((y : ℝ) / (Q2 : ℝ)) ∧
    (S : ℝ) * Real.log ((y : ℝ) / (Q2 : ℝ)) ≤ ((logInt y.toNat Q2_nat).2 : ℝ) := by
  have hy_nat : (y.toNat : ℝ) = (y : ℝ) := by
    have : (y.toNat : Int) = y := Int.toNat_of_nonneg (le_of_lt hy0)
    exact_mod_cast this
  have hQ2_eq : (Q2_nat : ℝ) = (Q2 : ℝ) := by norm_num [Q2_nat, Q2]
  rw [← hy_nat, ← hQ2_eq]
  apply logInt_sound (by decide : 0 < Q2_nat)
  · dsimp only [Q2_nat]; omega
  · dsimp only [Q2_nat, Q] at hy_hi ⊢; omega

private lemma gInt_Q_sound {y : Int} (hy0 : 0 ≤ y) (hy_hi : y ≤ 10 * Q) :
    ((gInt y.toNat Q_nat).1 : ℝ) ≤ (S : ℝ) * g ((y : ℝ) / (Q : ℝ)) ∧
    (S : ℝ) * g ((y : ℝ) / (Q : ℝ)) ≤ ((gInt y.toNat Q_nat).2 : ℝ) := by
  have hy_nat : (y.toNat : ℝ) = (y : ℝ) := by
    have : (y.toNat : Int) = y := Int.toNat_of_nonneg hy0
    exact_mod_cast this
  have hQ_eq : (Q_nat : ℝ) = (Q : ℝ) := by norm_num [Q_nat, Q]
  rw [← hy_nat, ← hQ_eq]
  apply gInt_sound (by decide : 0 < Q_nat)
  intro hne
  dsimp only [Q_nat, Q] at hy_hi ⊢
  omega

/-- Universal tangent bound for `Real.log`: for `0 < y` and `0 < y0`,
`Real.log y ≤ Real.log y0 + (y - y0) / y0`. -/
private lemma log_le_tangent {y y0 : ℝ} (hy : 0 < y) (hy0 : 0 < y0) :
    Real.log y ≤ Real.log y0 + (y - y0) / y0 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hy0)
  rw [Real.log_div (ne_of_gt hy) (ne_of_gt hy0)] at h
  have hsub : y / y0 - 1 = (y - y0) / y0 := by field_simp
  linarith

/-- Soundness of `checkBlocks` → `Sweep.ValidBlocks`. -/
lemma checkBlocks_sound {bR : Int} {b : ℝ} (hb : b ≤ (bR : ℝ) / (Q : ℝ))
    {blks : List (Int × Int × Int)} (hchk : checkBlocks bR blks = true) :
    ValidBlocks b (blocksToReal blks) := by
  have htail : ∀ (pv pρ : Int) (l : List (Int × Int × Int)),
      checkBlocksTail pv pρ l = true →
      ValidBlocks.ValidBlocksTail ((pv : ℝ) / (Q : ℝ)) (pρ : ℝ) (blocksToReal l) := by
    intro pv pρ l
    induction l generalizing pv pρ with
    | nil =>
      intro h
      simp only [checkBlocksTail, beq_iff_eq] at h
      subst h
      simp only [blocksToReal, List.map_nil, ValidBlocks.ValidBlocksTail]
      exact div_self (ne_of_gt Q_pos)
    | cons x xs ih =>
      rcases x with ⟨u, v, rho⟩
      intro h
      simp only [checkBlocksTail, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨⟨hu, huv⟩, hρ⟩, hrest⟩
      subst hu
      simp only [blocksToReal, List.map_cons, ValidBlocks.ValidBlocksTail]
      refine ⟨trivial, div_lt_div_of_pos_right (by exact_mod_cast huv) Q_pos, by exact_mod_cast hρ,
              ih v rho hrest⟩
  cases blks with
  | nil => simp [blocksToReal, ValidBlocks]
  | cons x xs =>
    rcases x with ⟨u, v, rho⟩
    simp only [checkBlocks, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hbu, huv⟩, hρ⟩, hrest⟩
    simp only [blocksToReal, List.map_cons, ValidBlocks]
    have hbuR : (bR : ℝ) / (Q : ℝ) ≤ (u : ℝ) / (Q : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hbu) (le_of_lt Q_pos)
    exact ⟨le_trans hb hbuR, div_lt_div_of_pos_right (by exact_mod_cast huv) Q_pos,
           by exact_mod_cast hρ, htail v rho xs hrest⟩

private lemma checkBlocks_elem_bounds {bR : Int} (hbR0 : 0 ≤ bR)
    {blks : List (Int × Int × Int)} (hchk : checkBlocks bR blks = true) :
    ∀ blk ∈ blks, 0 ≤ blk.1 ∧ blk.1 < blk.2.1 ∧ blk.2.1 ≤ Q ∧ 0 ≤ blk.2.2 := by
  have htail_le : ∀ (pv pρ : Int) (l : List (Int × Int × Int)),
      checkBlocksTail pv pρ l = true → pv ≤ Q := by
    intro pv pρ l
    induction l generalizing pv pρ with
    | nil => intro h; simp only [checkBlocksTail, beq_iff_eq] at h; omega
    | cons x xs ih =>
      rcases x with ⟨u, v, rho⟩
      intro h
      simp only [checkBlocksTail, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have := ih v rho h.2
      omega
  have htail_all : ∀ (pv pρ : Int) (l : List (Int × Int × Int)),
      0 ≤ pv → 0 ≤ pρ → checkBlocksTail pv pρ l = true →
      ∀ blk ∈ l, 0 ≤ blk.1 ∧ blk.1 < blk.2.1 ∧ blk.2.1 ≤ Q ∧ 0 ≤ blk.2.2 := by
    intro pv pρ l
    induction l generalizing pv pρ with
    | nil => intro _ _ _ _ hm; cases hm
    | cons x xs ih =>
      rcases x with ⟨u, v, rho⟩
      intro hpv hpρ h blk hm
      simp only [checkBlocksTail, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨⟨hu, huv⟩, hρ⟩, hrest⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · dsimp only; exact ⟨by omega, huv, htail_le v rho xs hrest, by omega⟩
      · exact ih v rho (by omega) (by omega) hrest blk hm'
  cases blks with
  | nil => intro _ hm; cases hm
  | cons x xs =>
    rcases x with ⟨u, v, rho⟩
    simp only [checkBlocks, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hbu, huv⟩, hρ⟩, hrest⟩
    intro blk hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · dsimp only; exact ⟨by omega, huv, htail_le v rho xs hrest, hρ⟩
    · exact htail_all v rho xs (by omega) hρ hrest blk hm'

private lemma findPen_sound {blks : List (Int × Int × Int)} {bR : Int}
    (hchk : checkBlocks bR blks = true) {t_hi_R : ℝ} {t_hi_I : Int}
    (htle : t_hi_R ≤ (t_hi_I : ℝ) / (Q : ℝ)) :
    findPenReal t_hi_R (blocksToReal blks) ≤ (findPen t_hi_I blks : ℝ) := by
  have hmono : ∀ (u v rho : Int) (rest : List (Int × Int × Int)),
      checkBlocksTail v rho rest = true →
      2 * (rho : ℝ) ≤ (findPen t_hi_I ((u, v, rho) :: rest) : ℝ) := by
    intro u v rho rest
    induction rest generalizing u v rho with
    | nil => intro _; simp [findPen]
    | cons x xs ih =>
      rcases x with ⟨u2, v2, rho2⟩
      intro ht
      simp only [checkBlocksTail, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
      rw [findPen]
      simp only [List.isEmpty_cons, Bool.or_false]
      split_ifs
      · push_cast; linarith
      · have h2 := ih u2 v2 rho2 ht.2
        have hρ : (rho : ℝ) ≤ (rho2 : ℝ) := by exact_mod_cast ht.1.2
        linarith
  have haux : ∀ (u v rho : Int) (rest : List (Int × Int × Int)),
      checkBlocksTail v rho rest = true →
      findPenReal t_hi_R (blocksToReal ((u, v, rho) :: rest)) ≤
        (findPen t_hi_I ((u, v, rho) :: rest) : ℝ) := by
    intro u v rho rest
    induction rest generalizing u v rho with
    | nil => intro _; simp [blocksToReal, findPenReal, findPen]
    | cons x xs ih =>
      rcases x with ⟨u2, v2, rho2⟩
      intro ht
      simp only [checkBlocksTail, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
      simp only [blocksToReal, List.map_cons]
      rw [findPenReal, findPen]
      simp only [List.isEmpty_cons, Bool.false_eq_true, or_false, Bool.or_false]
      by_cases hR : t_hi_R ≤ (v : ℝ) / (Q : ℝ)
      · by_cases hI : t_hi_I ≤ v
        · simp only [hR, hI, decide_eq_true_eq, ite_true]
          push_cast; exact le_refl _
        · simp only [hR, decide_eq_true_eq, hI, ite_true, ite_false]
          have h2 := hmono u2 v2 rho2 xs ht.2
          have hρ : (rho : ℝ) ≤ (rho2 : ℝ) := by exact_mod_cast ht.1.2
          linarith
      · by_cases hI : t_hi_I ≤ v
        · exfalso
          have hv : (t_hi_I : ℝ) / (Q : ℝ) ≤ (v : ℝ) / (Q : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hI) (le_of_lt Q_pos)
          exact hR (le_trans htle hv)
        · simp only [hR, decide_eq_true_eq, hI, ite_false]
          exact ih u2 v2 rho2 ht.2
  cases blks with
  | nil => simp [blocksToReal, findPenReal, findPen]
  | cons x xs =>
    rcases x with ⟨u, v, rho⟩
    simp only [checkBlocks, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact haux u v rho xs hchk.2

private lemma findPen_nonneg {bR : Int} {blks : List (Int × Int × Int)}
    (hchk : checkBlocks bR blks = true) (x : Int) : 0 ≤ findPen x blks := by
  have haux : ∀ (u v rho : Int) (rest : List (Int × Int × Int)),
      0 ≤ rho → checkBlocksTail v rho rest = true → 0 ≤ findPen x ((u, v, rho) :: rest) := by
    intro u v rho rest
    induction rest generalizing u v rho with
    | nil => intro hρ _; simp [findPen]; omega
    | cons y ys ih =>
      rcases y with ⟨u2, v2, rho2⟩
      intro hρ ht
      simp only [checkBlocksTail, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
      rw [findPen]
      simp only [List.isEmpty_cons, Bool.or_false]
      split_ifs
      · omega
      · exact ih u2 v2 rho2 (by omega) ht.2
  cases blks with
  | nil => simp [findPen]
  | cons y ys =>
    rcases y with ⟨u, v, rho⟩
    simp only [checkBlocks, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact haux u v rho ys hchk.1.2 hchk.2

/-- Soundness of `getPen`: `sweepPen (blocksToReal p.blocks) b s t ≤ (getPen p tR : ℝ)`. -/
lemma getPen_sound {p : LeafParams} {tR : Int} (hhead : checkLeafHeader p = true)
    {b s t : ℝ} (hbL : (p.bL : ℝ) / (Q : ℝ) ≤ b)
    (hsR : s ≤ (p.sR : ℝ) / (Q : ℝ)) (htR : t ≤ (tR : ℝ) / (Q : ℝ)) :
    sweepPen (blocksToReal p.blocks) b s t ≤ (getPen p tR : ℝ) := by
  simp only [checkLeafHeader, Bool.and_eq_true, decide_eq_true_eq] at hhead
  have hget_nn : (0 : ℝ) ≤ (getPen p tR : ℝ) := by
    have hnnI : 0 ≤ getPen p tR := by
      unfold getPen
      cases hbl : p.blocks with
      | nil => simp
      | cons x xs =>
        rcases x with ⟨e0, v0, rho0⟩
        dsimp only
        by_cases hc1 : p.sR > 0 ∧ tR > p.bL
        · have hb1 : (decide (p.sR > 0) && decide (tR > p.bL)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hc1
          simp only [hb1, ite_true]
          set thi := if tR + p.sR ≥ Q then Q else tR + p.sR
          by_cases hc2 : thi > e0
          · simp only [hc2, ite_true]
            exact findPen_nonneg (hbl ▸ hhead.2) thi
          · simp only [hc2, ite_false]; omega
        · have hb1 : (decide (p.sR > 0) && decide (tR > p.bL)) = false := by
            rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; tauto
          simp only [hb1, Bool.false_eq_true, ite_false]; omega
    exact_mod_cast hnnI
  cases hbl : p.blocks with
  | nil => simp [blocksToReal, sweepPen, getPen, hbl]
  | cons x xs =>
    rcases x with ⟨e0, v0, rho0⟩
    simp only [blocksToReal, List.map_cons, sweepPen]
    by_cases hcond : 0 < s ∧ b < t
    · simp only [hcond]
      have hsR_pos : 0 < p.sR := by
        have : (0 : ℝ) < (p.sR : ℝ) / (Q : ℝ) := lt_of_lt_of_le hcond.1 hsR
        have : (0 : ℝ) < (p.sR : ℝ) := (div_pos_iff_of_pos_right Q_pos).mp this
        exact_mod_cast this
      have htR_gt : p.bL < tR := by
        have : (p.bL : ℝ) / (Q : ℝ) < (tR : ℝ) / (Q : ℝ) :=
          lt_of_le_of_lt hbL (lt_of_lt_of_le hcond.2 htR)
        have : (p.bL : ℝ) < (tR : ℝ) := (div_lt_div_iff_of_pos_right Q_pos).mp this
        exact_mod_cast this
      set t_hi_I : Int := if tR + p.sR ≥ Q then Q else tR + p.sR
      have hthi_le : min 1 (t + s) ≤ (t_hi_I : ℝ) / (Q : ℝ) := by
        dsimp only [t_hi_I]
        split_ifs
        · rw [div_self (ne_of_gt Q_pos)]; exact min_le_left _ _
        · have hts : t + s ≤ ((tR + p.sR : Int) : ℝ) / (Q : ℝ) := by
            push_cast; rw [add_div]; linarith
          exact le_trans (min_le_right _ _) hts
      by_cases he0 : (e0 : ℝ) / (Q : ℝ) < min 1 (t + s)
      · simp only [he0, ite_true]
        have he0_I : e0 < t_hi_I := by
          have : (e0 : ℝ) / (Q : ℝ) < (t_hi_I : ℝ) / (Q : ℝ) := lt_of_lt_of_le he0 hthi_le
          have : (e0 : ℝ) < (t_hi_I : ℝ) := (div_lt_div_iff_of_pos_right Q_pos).mp this
          exact_mod_cast this
        have hget_eq : getPen p tR = findPen t_hi_I ((e0, v0, rho0) :: xs) := by
          unfold getPen
          rw [hbl]
          dsimp only
          have hc1 : (decide (p.sR > 0) && decide (tR > p.bL)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
          simp only [hc1, ite_true]
          change (if t_hi_I > e0 then findPen t_hi_I ((e0, v0, rho0) :: xs) else 0) = _
          have hc2 : t_hi_I > e0 := by omega
          simp only [hc2, ite_true]
        rw [hget_eq]
        have hfind := findPen_sound (hbl ▸ hhead.2) hthi_le
        simpa [blocksToReal] using hfind
      · simp only [he0, ite_false]; exact hget_nn
    · simp only [hcond, ite_false]; exact hget_nn

/-! ### Soundness of `evalBlocks` -/

private def PrevValid (t2 : Int) : Option (Int × Int × Int) → Prop
  | none => True
  | some (pe, plo, phi) =>
    2 * pe ≠ t2 ∧
    (plo : ℝ) ≤ (S : ℝ) * Real.log (|((2 * pe - t2 : Int) : ℝ)| / (Q2 : ℝ)) ∧
    (S : ℝ) * Real.log (|((2 * pe - t2 : Int) : ℝ)| / (Q2 : ℝ)) ≤ (phi : ℝ)

private lemma evalBlocks_mid_step {tL tR u v rho : Int}
    (hu0 : 0 ≤ u) (hvQ : v ≤ Q) (hρ : 0 ≤ rho)
    (huL_i : u ≤ tL) (htLR : tL < tR) (hRv_i : tR ≤ v) :
    let g1 := gInt (tL - u).toNat Q_nat
    let g2 := gInt (v - tL).toNat Q_nat
    let g3 := gInt (tR - u).toNat Q_nat
    let g4 := gInt (v - tR).toNat Q_nat
    let vLLo := g1.1 + g2.1
    let vLHi := g1.2 + g2.2
    let vRLo := g3.1 + g4.1
    let vRHi := g3.2 + g4.2
    ∃ B1 : ℝ,
      ((divFloor (rho * Q * (vRLo - vLHi)) (tR - tL) : Int) : ℝ) ≤ B1 ∧
      B1 ≤ ((divCeil (rho * Q * (vRHi - vLLo)) (tR - tL) : Int) : ℝ) ∧
      ∀ t : ℝ, (tL : ℝ) / (Q : ℝ) ≤ t → t ≤ (tR : ℝ) / (Q : ℝ) →
        (S : ℝ) * ((rho : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) t) ≤
          ((divCeil (rho * (vLHi + vRHi)) 2 : Int) : ℝ) +
            B1 * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by
  dsimp only
  have hρ0 : (0 : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hρ
  have hg1 := gInt_Q_sound (y := tL - u) (by omega) (by dsimp only [Q] at *; omega)
  have hg2 := gInt_Q_sound (y := v - tL) (by omega) (by dsimp only [Q] at *; omega)
  have hg3 := gInt_Q_sound (y := tR - u) (by omega) (by dsimp only [Q] at *; omega)
  have hg4 := gInt_Q_sound (y := v - tR) (by omega) (by dsimp only [Q] at *; omega)
  generalize gInt (tL - u).toNat Q_nat = g1 at hg1 ⊢
  generalize gInt (v - tL).toNat Q_nat = g2 at hg2 ⊢
  generalize gInt (tR - u).toNat Q_nat = g3 at hg3 ⊢
  generalize gInt (v - tR).toNat Q_nat = g4 at hg4 ⊢
  set vLLo := g1.1 + g2.1
  set vLHi := g1.2 + g2.2
  set vRLo := g3.1 + g4.1
  set vRHi := g3.2 + g4.2
  set dt := tR - tL
  set tm : ℝ := ((tL + tR : Int) : ℝ) / (Q2 : ℝ)
  have huL : (u : ℝ) / (Q : ℝ) ≤ (tL : ℝ) / (Q : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast huL_i) (le_of_lt Q_pos)
  have hLR : (tL : ℝ) / (Q : ℝ) < (tR : ℝ) / (Q : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast htLR) Q_pos
  have hRv : (tR : ℝ) / (Q : ℝ) ≤ (v : ℝ) / (Q : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hRv_i) (le_of_lt Q_pos)
  have hIval_L : Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tL : ℝ) / (Q : ℝ)) =
      g (((tL - u : Int) : ℝ) / (Q : ℝ)) + g (((v - tL : Int) : ℝ) / (Q : ℝ)) := by
    rw [Ival_eq_mid huL (le_trans (le_of_lt hLR) hRv)]
    push_cast; simp only [sub_div]
  have hIval_R : Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tR : ℝ) / (Q : ℝ)) =
      g (((tR - u : Int) : ℝ) / (Q : ℝ)) + g (((v - tR : Int) : ℝ) / (Q : ℝ)) := by
    rw [Ival_eq_mid (le_trans huL (le_of_lt hLR)) hRv]
    push_cast; simp only [sub_div]
  have hvL_bd : (vLLo : ℝ) ≤ (S : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tL : ℝ) / (Q : ℝ)) ∧
      (S : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tL : ℝ) / (Q : ℝ)) ≤ (vLHi : ℝ) := by
    rw [hIval_L, mul_add]; dsimp only [vLLo, vLHi]; simp only [Int.cast_add]
    constructor <;> linarith [hg1.1, hg1.2, hg2.1, hg2.2]
  have hvR_bd : (vRLo : ℝ) ≤ (S : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tR : ℝ) / (Q : ℝ)) ∧
      (S : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tR : ℝ) / (Q : ℝ)) ≤ (vRHi : ℝ) := by
    rw [hIval_R, mul_add]; dsimp only [vRLo, vRHi]; simp only [Int.cast_add]
    constructor <;> linarith [hg3.1, hg3.2, hg4.1, hg4.2]
  let B1 : ℝ := (S : ℝ) * ((rho : ℝ) *
    ((Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tR : ℝ) / (Q : ℝ)) -
      Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tL : ℝ) / (Q : ℝ))) /
     ((tR : ℝ) / (Q : ℝ) - (tL : ℝ) / (Q : ℝ))))
  have hdt_pos : (0 : Int) < dt := by dsimp only [dt]; omega
  have hdtR_pos : (0 : ℝ) < (dt : ℝ) := by exact_mod_cast hdt_pos
  have hB1_eq : B1 = (rho : ℝ) * (Q : ℝ) *
      ((S : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tR : ℝ) / (Q : ℝ)) -
       (S : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tL : ℝ) / (Q : ℝ))) / (dt : ℝ) := by
    dsimp only [B1, dt]; push_cast; field_simp
  have hB1_lo : ((divFloor (rho * Q * (vRLo - vLHi)) dt : Int) : ℝ) ≤ B1 := by
    have hf := divFloor_le_div (a := rho * Q * (vRLo - vLHi)) (b := dt) hdt_pos
    rw [hB1_eq]
    refine le_trans hf (div_le_div_of_nonneg_right ?_ (le_of_lt hdtR_pos))
    have hdiff : ((vRLo : ℝ) - (vLHi : ℝ)) ≤
        (S : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tR : ℝ) / (Q : ℝ)) -
        (S : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tL : ℝ) / (Q : ℝ)) := by
      linarith [hvR_bd.1, hvL_bd.2]
    have hmul := mul_le_mul_of_nonneg_left hdiff (mul_nonneg hρ0 (le_of_lt Q_pos))
    simpa only [Int.cast_mul, Int.cast_sub] using hmul
  have hB1_hi : B1 ≤ ((divCeil (rho * Q * (vRHi - vLLo)) dt : Int) : ℝ) := by
    have hc := div_le_divCeil (a := rho * Q * (vRHi - vLLo)) (b := dt) hdt_pos
    rw [hB1_eq]
    refine le_trans (div_le_div_of_nonneg_right ?_ (le_of_lt hdtR_pos)) hc
    have hdiff : (S : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tR : ℝ) / (Q : ℝ)) -
        (S : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tL : ℝ) / (Q : ℝ)) ≤
        ((vRHi : ℝ) - (vLLo : ℝ)) := by
      linarith [hvR_bd.2, hvL_bd.1]
    have hmul := mul_le_mul_of_nonneg_left hdiff (mul_nonneg hρ0 (le_of_lt Q_pos))
    simpa only [Int.cast_mul, Int.cast_sub] using hmul
  refine ⟨B1, hB1_lo, hB1_hi, ?_⟩
  intro t ht1 ht2
  have hsec := Ival_le_secant_mid huL hLR hRv ht1 ht2
  have htm_eq : ((tL : ℝ) / (Q : ℝ) + (tR : ℝ) / (Q : ℝ)) / 2 = tm := by
    dsimp only [tm]; rw [Q2_eq]; push_cast; field_simp
  rw [htm_eq] at hsec
  have hA_bd : (S : ℝ) * ((rho : ℝ) *
      ((Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tL : ℝ) / (Q : ℝ)) +
        Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tR : ℝ) / (Q : ℝ))) / 2)) ≤
      ((divCeil (rho * (vLHi + vRHi)) 2 : Int) : ℝ) := by
    have hc := div_le_divCeil (a := rho * (vLHi + vRHi)) (b := 2) (by decide : (0 : Int) < 2)
    simp only [Int.cast_mul, Int.cast_add, Int.cast_ofNat] at hc
    have hsum_le : (S : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tL : ℝ) / (Q : ℝ)) +
        (S : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tR : ℝ) / (Q : ℝ)) ≤
        (vLHi : ℝ) + (vRHi : ℝ) := by linarith [hvL_bd.2, hvR_bd.2]
    have hmul := mul_le_mul_of_nonneg_left hsum_le hρ0
    have hring : (S : ℝ) * ((rho : ℝ) *
        ((Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tL : ℝ) / (Q : ℝ)) +
          Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tR : ℝ) / (Q : ℝ))) / 2)) =
        (rho : ℝ) * ((S : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tL : ℝ) / (Q : ℝ)) +
          (S : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tR : ℝ) / (Q : ℝ))) / 2 := by ring
    linarith
  have hSρ : 0 ≤ (S : ℝ) * (rho : ℝ) := mul_nonneg (le_of_lt S_pos) hρ0
  have hmul := mul_le_mul_of_nonneg_left hsec hSρ
  have hring : (S : ℝ) * (rho : ℝ) *
      ((Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tL : ℝ) / (Q : ℝ)) +
        Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tR : ℝ) / (Q : ℝ))) / 2 +
       (Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tR : ℝ) / (Q : ℝ)) -
        Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tL : ℝ) / (Q : ℝ))) /
       ((tR : ℝ) / (Q : ℝ) - (tL : ℝ) / (Q : ℝ)) * (t - tm)) =
      (S : ℝ) * ((rho : ℝ) *
        ((Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tL : ℝ) / (Q : ℝ)) +
          Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) ((tR : ℝ) / (Q : ℝ))) / 2)) +
      B1 * (t - tm) := by dsimp only [B1]; ring
  have hringL : (S : ℝ) * ((rho : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) t) =
      (S : ℝ) * (rho : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) t := by ring
  linarith

private lemma evalBlocks_sound {tL tR : Int} (htL_lo : -Q ≤ tL) (htLR : tL < tR) (htR_hi : tR ≤ Q)
    (blks : List (Int × Int × Int))
    (hblks : ∀ blk ∈ blks, 0 ≤ blk.1 ∧ blk.1 < blk.2.1 ∧ blk.2.1 ≤ Q ∧ 0 ≤ blk.2.2)
    (prev : Option (Int × Int × Int)) (hprev : PrevValid (tL + tR) prev)
    (A0 BtLo0 BtHi0 : Int) (B0 : ℝ) (hB0 : (BtLo0 : ℝ) ≤ B0 ∧ B0 ≤ (BtHi0 : ℝ))
    (hok : (evalBlocks tL tR (tL + tR) (tR - tL) blks prev A0 BtLo0 BtHi0).1 = true) :
    ∃ Bt_add : ℝ,
      ((evalBlocks tL tR (tL + tR) (tR - tL) blks prev A0 BtLo0 BtHi0).2.2.1 : ℝ) ≤ B0 + Bt_add ∧
      B0 + Bt_add ≤ ((evalBlocks tL tR (tL + tR) (tR - tL) blks prev A0 BtLo0 BtHi0).2.2.2 : ℝ) ∧
      ∀ t : ℝ, (tL : ℝ) / (Q : ℝ) ≤ t → t ≤ (tR : ℝ) / (Q : ℝ) →
        (S : ℝ) * ((blocksToReal blks).map fun blk => blk.2.2 * Ival blk.1 blk.2.1 t).sum ≤
          (((evalBlocks tL tR (tL + tR) (tR - tL) blks prev A0 BtLo0 BtHi0).2.1 - A0 : Int) : ℝ) +
            Bt_add * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by
  induction blks generalizing prev A0 BtLo0 BtHi0 B0 with
  | nil =>
    refine ⟨0, by simpa [evalBlocks] using hB0.1, by simpa [evalBlocks] using hB0.2, ?_⟩
    intro t _ _
    simp [blocksToReal, evalBlocks]
  | cons x xs ih =>
    rcases x with ⟨u, v, rho⟩
    have hx := hblks (u, v, rho) (List.mem_cons_self ..)
    have hxs : ∀ blk ∈ xs, 0 ≤ blk.1 ∧ blk.1 < blk.2.1 ∧ blk.2.1 ≤ Q ∧ 0 ≤ blk.2.2 :=
      fun blk hm => hblks blk (List.mem_cons_of_mem _ hm)
    dsimp only at hx
    have hρ0 : (0 : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hx.2.2.2
    have hu_lt_v : (u : ℝ) / (Q : ℝ) < (v : ℝ) / (Q : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hx.2.1) Q_pos
    set t2 := tL + tR
    set dt := tR - tL
    set tm : ℝ := ((t2 : Int) : ℝ) / (Q2 : ℝ)
    rw [evalBlocks.eq_def] at hok ⊢
    dsimp only at hok ⊢
    by_cases hρz : rho = 0
    · have hbeq : (rho == 0) = true := beq_iff_eq.mpr hρz
      simp only [hbeq, ite_true] at hok ⊢
      obtain ⟨Bt_add, h1, h2, h3⟩ := ih hxs none trivial A0 BtLo0 BtHi0 B0 hB0 hok
      refine ⟨Bt_add, h1, h2, ?_⟩
      intro t ht1 ht2
      have hrest := h3 t ht1 ht2
      simp only [blocksToReal, List.map_cons, List.sum_cons, hρz, Int.cast_zero, zero_mul, zero_add]
      exact hrest
    · have hbeq : (rho == 0) = false := beq_false_of_ne hρz
      simp only [hbeq, Bool.false_eq_true, ite_false] at hok ⊢
      by_cases hleft : tR ≤ u
      · simp only [hleft, ite_true] at hok ⊢
        set du_i : Int := 2 * u - t2
        set dv_i : Int := 2 * v - t2
        have hdu_pos : 0 < du_i := by dsimp only [du_i, t2]; omega
        have hdv_pos : 0 < dv_i := by dsimp only [dv_i, t2]; omega
        have hdu_hi : du_i ≤ 20 * Q := by dsimp only [du_i, t2, Q] at *; omega
        have hdv_hi : dv_i ≤ 20 * Q := by dsimp only [dv_i, t2, Q] at *; omega
        set lu := match prev with
          | some (pe, plo, phi) => if pe == u then (plo, phi) else logInt du_i.toNat Q2_nat
          | none => logInt du_i.toNat Q2_nat
        set lv := logInt dv_i.toNat Q2_nat
        have hlu : (lu.1 : ℝ) ≤ (S : ℝ) * Real.log ((du_i : ℝ) / (Q2 : ℝ)) ∧
                   (S : ℝ) * Real.log ((du_i : ℝ) / (Q2 : ℝ)) ≤ (lu.2 : ℝ) := by
          dsimp only [lu]
          cases prev with
          | none => exact logInt_Q2_sound hdu_pos hdu_hi
          | some p3 =>
            rcases p3 with ⟨pe, plo, phi⟩
            dsimp only [PrevValid] at hprev
            by_cases hpe : pe = u
            · subst hpe
              simp only [beq_self_eq_true, ite_true]
              have habs : |((2 * pe - t2 : Int) : ℝ)| = (du_i : ℝ) := by
                dsimp only [du_i]; exact abs_of_pos (by exact_mod_cast hdu_pos)
              rw [habs] at hprev
              exact ⟨hprev.2.1, hprev.2.2⟩
            · simp only [beq_false_of_ne hpe, Bool.false_eq_true, ite_false]
              exact logInt_Q2_sound hdu_pos hdu_hi
        have hlv : (lv.1 : ℝ) ≤ (S : ℝ) * Real.log ((dv_i : ℝ) / (Q2 : ℝ)) ∧
                   (S : ℝ) * Real.log ((dv_i : ℝ) / (Q2 : ℝ)) ≤ (lv.2 : ℝ) :=
          logInt_Q2_sound hdv_pos hdv_hi
        have hprev' : PrevValid t2 (some (v, lv.1, lv.2)) := by
          refine ⟨by dsimp only [t2]; omega, ?_, ?_⟩
          · have habs : |((2 * v - t2 : Int) : ℝ)| = (dv_i : ℝ) := by
              dsimp only [dv_i]; exact abs_of_pos (by exact_mod_cast hdv_pos)
            rw [habs]; exact hlv.1
          · have habs : |((2 * v - t2 : Int) : ℝ)| = (dv_i : ℝ) := by
              dsimp only [dv_i]; exact abs_of_pos (by exact_mod_cast hdv_pos)
            rw [habs]; exact hlv.2
        have hdu_nat : (du_i.toNat : ℝ) = (du_i : ℝ) := by
          have h := Int.toNat_of_nonneg (le_of_lt hdu_pos); exact_mod_cast h
        have hdv_nat : (dv_i.toNat : ℝ) = (dv_i : ℝ) := by
          have h := Int.toNat_of_nonneg (le_of_lt hdv_pos); exact_mod_cast h
        have hgu := gFromLog_sound (d := du_i.toNat) (D := Q2) (lLo := lu.1) (lHi := lu.2)
          (by decide : (0 : Int) < Q2) (fun _ => by rw [hdu_nat]; exact hlu)
        have hgv := gFromLog_sound (d := dv_i.toNat) (D := Q2) (lLo := lv.1) (lHi := lv.2)
          (by decide : (0 : Int) < Q2) (fun _ => by rw [hdv_nat]; exact hlv)
        rw [hdu_nat] at hgu; rw [hdv_nat] at hgv
        have hdu_eq : (du_i : ℝ) / (Q2 : ℝ) = (u : ℝ) / (Q : ℝ) - tm := by
          dsimp only [du_i, tm]; rw [Q2_eq]; push_cast; field_simp
        have hdv_eq : (dv_i : ℝ) / (Q2 : ℝ) = (v : ℝ) / (Q : ℝ) - tm := by
          dsimp only [dv_i, tm]; rw [Q2_eq]; push_cast; field_simp
        let B1 : ℝ := (rho : ℝ) * ((S : ℝ) * (Real.log ((u : ℝ) / (Q : ℝ) - tm) - Real.log ((v : ℝ) / (Q : ℝ) - tm)))
        have hB1_lo : (rho : ℝ) * ((lu.1 : ℝ) - (lv.2 : ℝ)) ≤ B1 := by
          dsimp only [B1]; rw [← hdu_eq, ← hdv_eq]; nlinarith [hlu.1, hlv.2]
        have hB1_hi : B1 ≤ (rho : ℝ) * ((lu.2 : ℝ) - (lv.1 : ℝ)) := by
          dsimp only [B1]; rw [← hdu_eq, ← hdv_eq]; nlinarith [hlu.2, hlv.1]
        set guLo := (gFromLog du_i.toNat Q2 lu.1 lu.2).1
        set gvHi := (gFromLog dv_i.toNat Q2 lv.1 lv.2).2
        set A1 := A0 + rho * (gvHi - guLo)
        set BtLo1 := BtLo0 + rho * (lu.1 - lv.2)
        set BtHi1 := BtHi0 + rho * (lu.2 - lv.1)
        obtain ⟨Bt_rest, hr1, hr2, hr3⟩ := ih hxs (some (v, lv.1, lv.2)) hprev'
          A1 BtLo1 BtHi1 (B0 + B1)
          ⟨by dsimp only [BtLo1]; push_cast; linarith, by dsimp only [BtHi1]; push_cast; linarith⟩ hok
        refine ⟨B1 + Bt_rest, by linarith, by linarith, ?_⟩
        intro t ht1 ht2
        have hrest := hr3 t ht1 ht2
        have htm_lt_u : tm < (u : ℝ) / (Q : ℝ) := by
          have : (0 : ℝ) < (du_i : ℝ) / (Q2 : ℝ) := div_pos (by exact_mod_cast hdu_pos) Q2_pos
          linarith [hdu_eq]
        have ht_le_u : t ≤ (u : ℝ) / (Q : ℝ) :=
          le_trans ht2 (div_le_div_of_nonneg_right (by exact_mod_cast hleft) (le_of_lt Q_pos))
        have htan := Ival_le_tangent_left hu_lt_v htm_lt_u ht_le_u
        have hIval_tm : Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) tm =
            g ((dv_i : ℝ) / (Q2 : ℝ)) - g ((du_i : ℝ) / (Q2 : ℝ)) := by
          rw [Ival_eq_left (le_of_lt htm_lt_u) (le_of_lt hu_lt_v), hdu_eq, hdv_eq]
        have hblk_le : (S : ℝ) * ((rho : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) t) ≤
            (rho : ℝ) * ((gvHi : ℝ) - (guLo : ℝ)) + B1 * (t - tm) := by
          have h1 : (S : ℝ) * ((rho : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) t) ≤
              (rho : ℝ) * ((S : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) tm) + B1 * (t - tm) := by
            have hSρ : 0 ≤ (S : ℝ) * (rho : ℝ) := mul_nonneg (le_of_lt S_pos) hρ0
            have hmul := mul_le_mul_of_nonneg_left htan hSρ
            dsimp only [B1]; linarith
          have h2 : (S : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) tm ≤
              (gvHi : ℝ) - (guLo : ℝ) := by
            rw [hIval_tm, mul_sub]; linarith [hgu.1, hgv.2]
          have h3 := mul_le_mul_of_nonneg_left h2 hρ0
          linarith
        simp only [blocksToReal, List.map_cons, List.sum_cons, mul_add]
        dsimp only [blocksToReal] at hrest
        have hAdiff : (((evalBlocks tL tR t2 dt xs (some (v, lv.1, lv.2)) A1 BtLo1 BtHi1).2.1 - A0 : Int) : ℝ) =
            (((evalBlocks tL tR t2 dt xs (some (v, lv.1, lv.2)) A1 BtLo1 BtHi1).2.1 - A1 : Int) : ℝ) +
            (rho : ℝ) * ((gvHi : ℝ) - (guLo : ℝ)) := by
          dsimp only [A1]; push_cast; ring
        have hstep_eq : (B1 + Bt_rest) * (t - tm) = B1 * (t - tm) + Bt_rest * (t - tm) := by ring
        linarith
      · simp only [hleft, ite_false] at hok ⊢
        by_cases hright : tL ≥ v
        · simp only [hright, ite_true] at hok ⊢
          set du_i : Int := t2 - 2 * u
          set dv_i : Int := t2 - 2 * v
          have hdv_pos : 0 < dv_i := by dsimp only [dv_i, t2]; omega
          have hdu_pos : 0 < du_i := by dsimp only [du_i, t2]; omega
          have hdu_hi : du_i ≤ 20 * Q := by dsimp only [du_i, t2, Q] at *; omega
          have hdv_hi : dv_i ≤ 20 * Q := by dsimp only [dv_i, t2, Q] at *; omega
          set lu := match prev with
            | some (pe, plo, phi) => if pe == u then (plo, phi) else logInt du_i.toNat Q2_nat
            | none => logInt du_i.toNat Q2_nat
          set lv := logInt dv_i.toNat Q2_nat
          have hlu : (lu.1 : ℝ) ≤ (S : ℝ) * Real.log ((du_i : ℝ) / (Q2 : ℝ)) ∧
                     (S : ℝ) * Real.log ((du_i : ℝ) / (Q2 : ℝ)) ≤ (lu.2 : ℝ) := by
            dsimp only [lu]
            cases prev with
            | none => exact logInt_Q2_sound hdu_pos hdu_hi
            | some p3 =>
              rcases p3 with ⟨pe, plo, phi⟩
              dsimp only [PrevValid] at hprev
              by_cases hpe : pe = u
              · subst hpe
                simp only [beq_self_eq_true, ite_true]
                have habs : |((2 * pe - t2 : Int) : ℝ)| = (du_i : ℝ) := by
                  dsimp only [du_i]
                  have hneg : ((2 * pe - t2 : Int) : ℝ) = -((t2 - 2 * pe : Int) : ℝ) := by push_cast; ring
                  rw [hneg, abs_neg, abs_of_pos (by exact_mod_cast hdu_pos)]
                rw [habs] at hprev
                exact ⟨hprev.2.1, hprev.2.2⟩
              · simp only [beq_false_of_ne hpe, Bool.false_eq_true, ite_false]
                exact logInt_Q2_sound hdu_pos hdu_hi
          have hlv : (lv.1 : ℝ) ≤ (S : ℝ) * Real.log ((dv_i : ℝ) / (Q2 : ℝ)) ∧
                     (S : ℝ) * Real.log ((dv_i : ℝ) / (Q2 : ℝ)) ≤ (lv.2 : ℝ) :=
            logInt_Q2_sound hdv_pos hdv_hi
          have hprev' : PrevValid t2 (some (v, lv.1, lv.2)) := by
            refine ⟨by dsimp only [t2]; omega, ?_, ?_⟩
            · have habs : |((2 * v - t2 : Int) : ℝ)| = (dv_i : ℝ) := by
                dsimp only [dv_i]
                have hneg : ((2 * v - t2 : Int) : ℝ) = -((t2 - 2 * v : Int) : ℝ) := by push_cast; ring
                rw [hneg, abs_neg, abs_of_pos (by exact_mod_cast hdv_pos)]
              rw [habs]; exact hlv.1
            · have habs : |((2 * v - t2 : Int) : ℝ)| = (dv_i : ℝ) := by
                dsimp only [dv_i]
                have hneg : ((2 * v - t2 : Int) : ℝ) = -((t2 - 2 * v : Int) : ℝ) := by push_cast; ring
                rw [hneg, abs_neg, abs_of_pos (by exact_mod_cast hdv_pos)]
              rw [habs]; exact hlv.2
          have hdu_nat : (du_i.toNat : ℝ) = (du_i : ℝ) := by
            have h := Int.toNat_of_nonneg (le_of_lt hdu_pos); exact_mod_cast h
          have hdv_nat : (dv_i.toNat : ℝ) = (dv_i : ℝ) := by
            have h := Int.toNat_of_nonneg (le_of_lt hdv_pos); exact_mod_cast h
          have hgu := gFromLog_sound (d := du_i.toNat) (D := Q2) (lLo := lu.1) (lHi := lu.2)
            (by decide : (0 : Int) < Q2) (fun _ => by rw [hdu_nat]; exact hlu)
          have hgv := gFromLog_sound (d := dv_i.toNat) (D := Q2) (lLo := lv.1) (lHi := lv.2)
            (by decide : (0 : Int) < Q2) (fun _ => by rw [hdv_nat]; exact hlv)
          rw [hdu_nat] at hgu; rw [hdv_nat] at hgv
          have hdu_eq : (du_i : ℝ) / (Q2 : ℝ) = tm - (u : ℝ) / (Q : ℝ) := by
            dsimp only [du_i, tm]; rw [Q2_eq]; push_cast; field_simp
          have hdv_eq : (dv_i : ℝ) / (Q2 : ℝ) = tm - (v : ℝ) / (Q : ℝ) := by
            dsimp only [dv_i, tm]; rw [Q2_eq]; push_cast; field_simp
          let B1 : ℝ := (rho : ℝ) * ((S : ℝ) * (Real.log (tm - (u : ℝ) / (Q : ℝ)) - Real.log (tm - (v : ℝ) / (Q : ℝ))))
          have hB1_lo : (rho : ℝ) * ((lu.1 : ℝ) - (lv.2 : ℝ)) ≤ B1 := by
            dsimp only [B1]; rw [← hdu_eq, ← hdv_eq]; nlinarith [hlu.1, hlv.2]
          have hB1_hi : B1 ≤ (rho : ℝ) * ((lu.2 : ℝ) - (lv.1 : ℝ)) := by
            dsimp only [B1]; rw [← hdu_eq, ← hdv_eq]; nlinarith [hlu.2, hlv.1]
          set guHi := (gFromLog du_i.toNat Q2 lu.1 lu.2).2
          set gvLo := (gFromLog dv_i.toNat Q2 lv.1 lv.2).1
          set A1 := A0 + rho * (guHi - gvLo)
          set BtLo1 := BtLo0 + rho * (lu.1 - lv.2)
          set BtHi1 := BtHi0 + rho * (lu.2 - lv.1)
          obtain ⟨Bt_rest, hr1, hr2, hr3⟩ := ih hxs (some (v, lv.1, lv.2)) hprev'
            A1 BtLo1 BtHi1 (B0 + B1)
            ⟨by dsimp only [BtLo1]; push_cast; linarith, by dsimp only [BtHi1]; push_cast; linarith⟩ hok
          refine ⟨B1 + Bt_rest, by linarith, by linarith, ?_⟩
          intro t ht1 ht2
          have hrest := hr3 t ht1 ht2
          have hv_lt_tm : (v : ℝ) / (Q : ℝ) < tm := by
            have : (0 : ℝ) < (dv_i : ℝ) / (Q2 : ℝ) := div_pos (by exact_mod_cast hdv_pos) Q2_pos
            linarith [hdv_eq]
          have hv_le_t : (v : ℝ) / (Q : ℝ) ≤ t :=
            le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hright) (le_of_lt Q_pos)) ht1
          have htan := Ival_le_tangent_right hu_lt_v hv_lt_tm hv_le_t
          have hIval_tm : Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) tm =
              g ((du_i : ℝ) / (Q2 : ℝ)) - g ((dv_i : ℝ) / (Q2 : ℝ)) := by
            rw [Ival_eq_right (le_of_lt hu_lt_v) (le_of_lt hv_lt_tm), hdu_eq, hdv_eq]
          have hblk_le : (S : ℝ) * ((rho : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) t) ≤
              (rho : ℝ) * ((guHi : ℝ) - (gvLo : ℝ)) + B1 * (t - tm) := by
            have h1 : (S : ℝ) * ((rho : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) t) ≤
                (rho : ℝ) * ((S : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) tm) + B1 * (t - tm) := by
              have hSρ : 0 ≤ (S : ℝ) * (rho : ℝ) := mul_nonneg (le_of_lt S_pos) hρ0
              have hmul := mul_le_mul_of_nonneg_left htan hSρ
              dsimp only [B1]; linarith
            have h2 : (S : ℝ) * Ival ((u : ℝ) / (Q : ℝ)) ((v : ℝ) / (Q : ℝ)) tm ≤
                (guHi : ℝ) - (gvLo : ℝ) := by
              rw [hIval_tm, mul_sub]; linarith [hgu.2, hgv.1]
            have h3 := mul_le_mul_of_nonneg_left h2 hρ0
            linarith
          simp only [blocksToReal, List.map_cons, List.sum_cons, mul_add]
          dsimp only [blocksToReal] at hrest
          have hAdiff : (((evalBlocks tL tR t2 dt xs (some (v, lv.1, lv.2)) A1 BtLo1 BtHi1).2.1 - A0 : Int) : ℝ) =
              (((evalBlocks tL tR t2 dt xs (some (v, lv.1, lv.2)) A1 BtLo1 BtHi1).2.1 - A1 : Int) : ℝ) +
              (rho : ℝ) * ((guHi : ℝ) - (gvLo : ℝ)) := by
            dsimp only [A1]; push_cast; ring
          have hstep_eq : (B1 + Bt_rest) * (t - tm) = B1 * (t - tm) + Bt_rest * (t - tm) := by ring
          linarith
        · simp only [hright, ite_false] at hok ⊢
          by_cases hmid : u ≤ tL ∧ tR ≤ v
          · have hmid_b : (decide (u ≤ tL) && decide (tR ≤ v)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hmid
            simp only [hmid_b, ite_true] at hok ⊢
            obtain ⟨B1, hB1_lo, hB1_hi, hB1_le⟩ :=
              evalBlocks_mid_step hx.1 hx.2.2.1 hx.2.2.2 hmid.1 htLR hmid.2
            generalize gInt (tL - u).toNat Q_nat = g1 at hB1_lo hB1_hi hB1_le hok ⊢
            generalize gInt (v - tL).toNat Q_nat = g2 at hB1_lo hB1_hi hB1_le hok ⊢
            generalize gInt (tR - u).toNat Q_nat = g3 at hB1_lo hB1_hi hB1_le hok ⊢
            generalize gInt (v - tR).toNat Q_nat = g4 at hB1_lo hB1_hi hB1_le hok ⊢
            set vLLo := g1.1 + g2.1
            set vLHi := g1.2 + g2.2
            set vRLo := g3.1 + g4.1
            set vRHi := g3.2 + g4.2
            set A1 := A0 + divCeil (rho * (vLHi + vRHi)) 2
            set BtLo1 := BtLo0 + divFloor (rho * Q * (vRLo - vLHi)) dt
            set BtHi1 := BtHi0 + divCeil (rho * Q * (vRHi - vLLo)) dt
            obtain ⟨Bt_rest, hr1, hr2, hr3⟩ := ih hxs none trivial
              A1 BtLo1 BtHi1 (B0 + B1)
              ⟨by dsimp only [BtLo1]; simp only [Int.cast_add]; linarith,
               by dsimp only [BtHi1]; simp only [Int.cast_add]; linarith⟩ hok
            refine ⟨B1 + Bt_rest, by linarith, by linarith, ?_⟩
            intro t ht1 ht2
            have hrest := hr3 t ht1 ht2
            have hblk_le := hB1_le t ht1 ht2
            simp only [blocksToReal, List.map_cons, List.sum_cons, mul_add]
            dsimp only [blocksToReal] at hrest
            have hAdiff : (((evalBlocks tL tR t2 dt xs none A1 BtLo1 BtHi1).2.1 - A0 : Int) : ℝ) =
                (((evalBlocks tL tR t2 dt xs none A1 BtLo1 BtHi1).2.1 - A1 : Int) : ℝ) +
                ((divCeil (rho * (vLHi + vRHi)) 2 : Int) : ℝ) := by
              dsimp only [A1]; simp only [Int.cast_sub, Int.cast_add]; ring
            have hstep_eq : (B1 + Bt_rest) * (t - tm) = B1 * (t - tm) + Bt_rest * (t - tm) := by ring
            linarith
          · have hmid_b : (decide (u ≤ tL) && decide (tR ≤ v)) = false := by
              rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; tauto
            simp only [hmid_b, Bool.false_eq_true, ite_false] at hok

/-! ### Soundness of Modular Point-Weight Steps -/

private lemma stepW1Mono_sound {w1 tL tR a_max : Int}
    (hw1 : 0 ≤ w1) (htL_lo : -Q ≤ tL) (htLR : tL < tR) (htR_hi : tR ≤ Q) (ham : a_max ≤ 2 * Q)
    (hok : (stepW1Mono w1 tL tR (tL + tR) a_max).1 = true)
    {a t : ℝ} (hta_pos : 0 < t + a) (ha_le : a ≤ (a_max : ℝ) / (Q : ℝ))
    (htR : t ≤ (tR : ℝ) / (Q : ℝ)) :
    ∃ dB : ℝ,
      ((stepW1Mono w1 tL tR (tL + tR) a_max).2.2.1 : ℝ) ≤ dB ∧
      dB ≤ ((stepW1Mono w1 tL tR (tL + tR) a_max).2.2.2 : ℝ) ∧
      (S : ℝ) * ((w1 : ℝ) * Real.log (t + a)) ≤
        ((stepW1Mono w1 tL tR (tL + tR) a_max).2.1 : ℝ) +
          dB * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by
  have hw1R : (0 : ℝ) ≤ (w1 : ℝ) := by exact_mod_cast hw1
  unfold stepW1Mono at hok ⊢
  by_cases hwz : w1 = 0
  · simp only [beq_iff_eq.mpr hwz, ite_true]
    exact ⟨0, by norm_num, by norm_num, by simp [hwz]⟩
  · simp only [beq_false_of_ne hwz, Bool.false_eq_true, ite_false] at hok ⊢
    by_cases hc1 : tL + a_max ≤ 0
    · simp only [hc1, ite_true] at hok ⊢
      by_cases hc2 : tR + a_max ≤ 0
      · simp only [hc2, ite_true] at hok; cases hok
      · simp only [hc2, ite_false]
        have hy_pos : 0 < tR + a_max := by omega
        have hy_hi : tR + a_max ≤ 10 * Q := by dsimp only [Q] at *; omega
        have hl := logInt_Q_sound hy_pos hy_hi
        have hle : t + a ≤ ((tR + a_max : Int) : ℝ) / (Q : ℝ) := by
          push_cast; rw [add_div]; linarith
        have hlog := Real.log_le_log hta_pos hle
        refine ⟨0, by norm_num, by norm_num, ?_⟩
        have h1 : (S : ℝ) * Real.log (t + a) ≤ ((logInt (tR + a_max).toNat Q_nat).2 : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hlog (le_of_lt S_pos)) hl.2
        have h2 := mul_le_mul_of_nonneg_left h1 hw1R
        simp only [Int.cast_mul]; linarith
    · simp only [hc1, ite_false] at hok ⊢
      set y0 : Int := tL + tR + 2 * a_max
      by_cases hc3 : y0 ≤ 0
      · simp only [hc3, ite_true] at hok; cases hok
      · simp only [hc3, ite_false]
        have hy0_pos : 0 < y0 := by omega
        have hy0_hi : y0 ≤ 20 * Q := by dsimp only [y0, Q] at *; omega
        have hl := logInt_Q2_sound hy0_pos hy0_hi
        have hy0R_pos : (0 : ℝ) < (y0 : ℝ) / (Q2 : ℝ) := div_pos (by exact_mod_cast hy0_pos) Q2_pos
        have hta_le : t + a ≤ (y0 : ℝ) / (Q2 : ℝ) + (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by
          have heq : (y0 : ℝ) / (Q2 : ℝ) + (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) =
              t + (a_max : ℝ) / (Q : ℝ) := by
            dsimp only [y0]; rw [Q2_eq]; push_cast; ring
          linarith
        have htan := log_le_tangent hta_pos hy0R_pos
        let dB : ℝ := (S : ℝ) * ((w1 : ℝ) / ((y0 : ℝ) / (Q2 : ℝ)))
        have hdB_eq : dB = ((w1 * Q2 * S : Int) : ℝ) / (y0 : ℝ) := by
          dsimp only [dB]; push_cast; field_simp
        have hlo := divFloor_le_div (a := w1 * Q2 * S) (b := y0) hy0_pos
        have hhi := div_le_divCeil (a := w1 * Q2 * S) (b := y0) hy0_pos
        refine ⟨dB, by linarith, by linarith, ?_⟩
        have hlog_le : Real.log (t + a) ≤ Real.log ((y0 : ℝ) / (Q2 : ℝ)) +
            (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) / ((y0 : ℝ) / (Q2 : ℝ)) := by
          have h1 : (t + a - (y0 : ℝ) / (Q2 : ℝ)) / ((y0 : ℝ) / (Q2 : ℝ)) ≤
              (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) / ((y0 : ℝ) / (Q2 : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hy0R_pos)
          linarith
        have hS1 : (S : ℝ) * ((w1 : ℝ) * Real.log (t + a)) ≤
            (w1 : ℝ) * ((S : ℝ) * Real.log ((y0 : ℝ) / (Q2 : ℝ))) +
            dB * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by
          have hSw : 0 ≤ (S : ℝ) * (w1 : ℝ) := mul_nonneg (le_of_lt S_pos) hw1R
          have hm := mul_le_mul_of_nonneg_left hlog_le hSw
          have hring : (S : ℝ) * (w1 : ℝ) * (Real.log ((y0 : ℝ) / (Q2 : ℝ)) +
              (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) / ((y0 : ℝ) / (Q2 : ℝ))) =
              (w1 : ℝ) * ((S : ℝ) * Real.log ((y0 : ℝ) / (Q2 : ℝ))) +
              dB * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by dsimp only [dB]; ring
          have hringL : (S : ℝ) * ((w1 : ℝ) * Real.log (t + a)) =
              (S : ℝ) * (w1 : ℝ) * Real.log (t + a) := by ring
          linarith
        have hw_hl := mul_le_mul_of_nonneg_left hl.2 hw1R
        simp only [Int.cast_mul]; linarith

private lemma stepW2Mono_sound {w2 bL bR tL tR : Int}
    (hw2 : 0 ≤ w2) (hbL0 : 0 ≤ bL) (hbR1 : bR ≤ Q)
    (htL_lo : -Q ≤ tL) (htLR : tL < tR) (htR_hi : tR ≤ Q)
    (hok : (stepW2Mono w2 bL bR tL tR (tL + tR)).1 = true)
    {b t : ℝ} (htb_pos : 0 < |t - b|)
    (hbL : (bL : ℝ) / (Q : ℝ) ≤ b) (hbR : b ≤ (bR : ℝ) / (Q : ℝ))
    (htL : (tL : ℝ) / (Q : ℝ) ≤ t) (htR : t ≤ (tR : ℝ) / (Q : ℝ)) :
    ∃ dB : ℝ,
      ((stepW2Mono w2 bL bR tL tR (tL + tR)).2.2.1 : ℝ) ≤ dB ∧
      dB ≤ ((stepW2Mono w2 bL bR tL tR (tL + tR)).2.2.2 : ℝ) ∧
      (S : ℝ) * ((w2 : ℝ) * Real.log |t - b|) ≤
        ((stepW2Mono w2 bL bR tL tR (tL + tR)).2.1 : ℝ) +
          dB * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by
  have hw2R : (0 : ℝ) ≤ (w2 : ℝ) := by exact_mod_cast hw2
  unfold stepW2Mono at hok ⊢
  by_cases hwz : w2 = 0
  · simp only [beq_iff_eq.mpr hwz, ite_true]
    exact ⟨0, by norm_num, by norm_num, by simp [hwz]⟩
  · simp only [beq_false_of_ne hwz, Bool.false_eq_true, ite_false] at hok ⊢
    by_cases hc1 : tR ≤ bL ∧ 2 * bR - (tL + tR) > 0
    · have hb1 : (decide (tR ≤ bL) && decide (2 * bR - (tL + tR) > 0)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hc1
      simp only [hb1, ite_true]
      set y0 : Int := 2 * bR - (tL + tR)
      have hy0_pos : 0 < y0 := hc1.2
      have hy0_hi : y0 ≤ 20 * Q := by dsimp only [y0, Q] at *; omega
      have hl := logInt_Q2_sound hy0_pos hy0_hi
      have hy0R_pos : (0 : ℝ) < (y0 : ℝ) / (Q2 : ℝ) := div_pos (by exact_mod_cast hy0_pos) Q2_pos
      have ht_le_b : t ≤ b :=
        le_trans htR (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hc1.1) (le_of_lt Q_pos)) hbL)
      have habs_le : |t - b| ≤ (y0 : ℝ) / (Q2 : ℝ) - (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by
        rw [abs_of_nonpos (by linarith)]
        have heq : (y0 : ℝ) / (Q2 : ℝ) - (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) =
            (bR : ℝ) / (Q : ℝ) - t := by
          dsimp only [y0]; rw [Q2_eq]; push_cast; ring
        linarith
      have htan := log_le_tangent htb_pos hy0R_pos
      let dB : ℝ := -((S : ℝ) * ((w2 : ℝ) / ((y0 : ℝ) / (Q2 : ℝ))))
      have hdB_eq : -dB = ((w2 * Q2 * S : Int) : ℝ) / (y0 : ℝ) := by
        dsimp only [dB]; push_cast; field_simp
      have hlo := divFloor_le_div (a := w2 * Q2 * S) (b := y0) hy0_pos
      have hhi := div_le_divCeil (a := w2 * Q2 * S) (b := y0) hy0_pos
      refine ⟨dB, by simp only [Int.cast_neg]; linarith, by simp only [Int.cast_neg]; linarith, ?_⟩
      have hlog_le : Real.log |t - b| ≤ Real.log ((y0 : ℝ) / (Q2 : ℝ)) -
          (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) / ((y0 : ℝ) / (Q2 : ℝ)) := by
        have h1 : (|t - b| - (y0 : ℝ) / (Q2 : ℝ)) / ((y0 : ℝ) / (Q2 : ℝ)) ≤
            (-(t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ))) / ((y0 : ℝ) / (Q2 : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hy0R_pos)
        linarith [neg_div ((y0 : ℝ) / (Q2 : ℝ)) (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ))]
      have hS2 : (S : ℝ) * ((w2 : ℝ) * Real.log |t - b|) ≤
          (w2 : ℝ) * ((S : ℝ) * Real.log ((y0 : ℝ) / (Q2 : ℝ))) +
          dB * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by
        have hSw : 0 ≤ (S : ℝ) * (w2 : ℝ) := mul_nonneg (le_of_lt S_pos) hw2R
        have hm := mul_le_mul_of_nonneg_left hlog_le hSw
        have hring : (S : ℝ) * (w2 : ℝ) * (Real.log ((y0 : ℝ) / (Q2 : ℝ)) -
            (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) / ((y0 : ℝ) / (Q2 : ℝ))) =
            (w2 : ℝ) * ((S : ℝ) * Real.log ((y0 : ℝ) / (Q2 : ℝ))) +
            dB * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by dsimp only [dB]; ring
        have hringL : (S : ℝ) * ((w2 : ℝ) * Real.log |t - b|) =
            (S : ℝ) * (w2 : ℝ) * Real.log |t - b| := by ring
        linarith
      have hw_hl := mul_le_mul_of_nonneg_left hl.2 hw2R
      simp only [Int.cast_mul]; linarith
    · have hb1 : (decide (tR ≤ bL) && decide (2 * bR - (tL + tR) > 0)) = false := by
        rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; tauto
      simp only [hb1, Bool.false_eq_true, ite_false] at hok ⊢
      by_cases hc2 : tL ≥ bR ∧ (tL + tR) - 2 * bL > 0
      · have hb2 : (decide (tL ≥ bR) && decide ((tL + tR) - 2 * bL > 0)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hc2
        simp only [hb2, ite_true]
        set y0 : Int := (tL + tR) - 2 * bL
        have hy0_pos : 0 < y0 := hc2.2
        have hy0_hi : y0 ≤ 20 * Q := by dsimp only [y0, Q] at *; omega
        have hl := logInt_Q2_sound hy0_pos hy0_hi
        have hy0R_pos : (0 : ℝ) < (y0 : ℝ) / (Q2 : ℝ) := div_pos (by exact_mod_cast hy0_pos) Q2_pos
        have hb_le_t : b ≤ t :=
          le_trans hbR (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hc2.1) (le_of_lt Q_pos)) htL)
        have habs_le : |t - b| ≤ (y0 : ℝ) / (Q2 : ℝ) + (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by
          rw [abs_of_nonneg (by linarith)]
          have heq : (y0 : ℝ) / (Q2 : ℝ) + (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) =
              t - (bL : ℝ) / (Q : ℝ) := by
            dsimp only [y0]; rw [Q2_eq]; push_cast; ring
          linarith
        have htan := log_le_tangent htb_pos hy0R_pos
        let dB : ℝ := (S : ℝ) * ((w2 : ℝ) / ((y0 : ℝ) / (Q2 : ℝ)))
        have hdB_eq : dB = ((w2 * Q2 * S : Int) : ℝ) / (y0 : ℝ) := by
          dsimp only [dB]; push_cast; field_simp
        have hlo := divFloor_le_div (a := w2 * Q2 * S) (b := y0) hy0_pos
        have hhi := div_le_divCeil (a := w2 * Q2 * S) (b := y0) hy0_pos
        refine ⟨dB, by linarith, by linarith, ?_⟩
        have hlog_le : Real.log |t - b| ≤ Real.log ((y0 : ℝ) / (Q2 : ℝ)) +
            (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) / ((y0 : ℝ) / (Q2 : ℝ)) := by
          have h1 : (|t - b| - (y0 : ℝ) / (Q2 : ℝ)) / ((y0 : ℝ) / (Q2 : ℝ)) ≤
              (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) / ((y0 : ℝ) / (Q2 : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hy0R_pos)
          linarith
        have hS2 : (S : ℝ) * ((w2 : ℝ) * Real.log |t - b|) ≤
            (w2 : ℝ) * ((S : ℝ) * Real.log ((y0 : ℝ) / (Q2 : ℝ))) +
            dB * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by
          have hSw : 0 ≤ (S : ℝ) * (w2 : ℝ) := mul_nonneg (le_of_lt S_pos) hw2R
          have hm := mul_le_mul_of_nonneg_left hlog_le hSw
          have hring : (S : ℝ) * (w2 : ℝ) * (Real.log ((y0 : ℝ) / (Q2 : ℝ)) +
              (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) / ((y0 : ℝ) / (Q2 : ℝ))) =
              (w2 : ℝ) * ((S : ℝ) * Real.log ((y0 : ℝ) / (Q2 : ℝ))) +
              dB * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by dsimp only [dB]; ring
          have hringL : (S : ℝ) * ((w2 : ℝ) * Real.log |t - b|) =
              (S : ℝ) * (w2 : ℝ) * Real.log |t - b| := by ring
          linarith
        have hw_hl := mul_le_mul_of_nonneg_left hl.2 hw2R
        simp only [Int.cast_mul]; linarith
      · have hb2 : (decide (tL ≥ bR) && decide ((tL + tR) - 2 * bL > 0)) = false := by
          rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; tauto
        simp only [hb2, Bool.false_eq_true, ite_false] at hok ⊢
        set dm : Int := if tR - bL ≥ bR - tL then tR - bL else bR - tL
        by_cases hdm : dm ≤ 0
        · simp only [hdm, ite_true] at hok; cases hok
        · simp only [hdm, ite_false]
          have hdm_pos : 0 < dm := by omega
          have hdm_hi : dm ≤ 10 * Q := by dsimp only [dm, Q] at *; split_ifs <;> omega
          have hl := logInt_Q_sound hdm_pos hdm_hi
          have habs_le : |t - b| ≤ (dm : ℝ) / (Q : ℝ) := by
            have h1 : t - b ≤ ((tR - bL : Int) : ℝ) / (Q : ℝ) := by push_cast; rw [sub_div]; linarith
            have h2 : b - t ≤ ((bR - tL : Int) : ℝ) / (Q : ℝ) := by push_cast; rw [sub_div]; linarith
            have hdm1 : ((tR - bL : Int) : ℝ) / (Q : ℝ) ≤ (dm : ℝ) / (Q : ℝ) :=
              div_le_div_of_nonneg_right (by dsimp only [dm]; split_ifs <;> exact_mod_cast (by omega)) (le_of_lt Q_pos)
            have hdm2 : ((bR - tL : Int) : ℝ) / (Q : ℝ) ≤ (dm : ℝ) / (Q : ℝ) :=
              div_le_div_of_nonneg_right (by dsimp only [dm]; split_ifs <;> exact_mod_cast (by omega)) (le_of_lt Q_pos)
            rw [abs_le]; constructor <;> linarith
          have hlog := Real.log_le_log htb_pos habs_le
          refine ⟨0, by norm_num, by norm_num, ?_⟩
          have h1 : (S : ℝ) * Real.log |t - b| ≤ ((logInt dm.toNat Q_nat).2 : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_left hlog (le_of_lt S_pos)) hl.2
          have h2 := mul_le_mul_of_nonneg_left h1 hw2R
          simp only [Int.cast_mul]; linarith

private lemma stepW3Mono_sound {w3 RR tL tR : Int}
    (hw3 : 0 ≤ w3) (hRR1 : RR ≤ Q) (htL_lo : -Q ≤ tL) (htLR : tL < tR)
    (hok : (stepW3Mono w3 RR tL tR (tL + tR)).1 = true)
    {R t : ℝ} (htR_pos : 0 < 1 + R - t) (hRR : R ≤ (RR : ℝ) / (Q : ℝ))
    (htL : (tL : ℝ) / (Q : ℝ) ≤ t) :
    ∃ dB : ℝ,
      ((stepW3Mono w3 RR tL tR (tL + tR)).2.2.1 : ℝ) ≤ dB ∧
      dB ≤ ((stepW3Mono w3 RR tL tR (tL + tR)).2.2.2 : ℝ) ∧
      (S : ℝ) * ((w3 : ℝ) * Real.log (1 + R - t)) ≤
        ((stepW3Mono w3 RR tL tR (tL + tR)).2.1 : ℝ) +
          dB * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by
  have hw3R : (0 : ℝ) ≤ (w3 : ℝ) := by exact_mod_cast hw3
  unfold stepW3Mono at hok ⊢
  by_cases hwz : w3 = 0
  · simp only [beq_iff_eq.mpr hwz, ite_true]
    exact ⟨0, by norm_num, by norm_num, by simp [hwz]⟩
  · simp only [beq_false_of_ne hwz, Bool.false_eq_true, ite_false] at hok ⊢
    by_cases hc1 : Q + RR - tR ≤ 0
    · simp only [hc1, ite_true] at hok ⊢
      by_cases hc2 : Q + RR - tL ≤ 0
      · simp only [hc2, ite_true] at hok; cases hok
      · simp only [hc2, ite_false]
        have hy_pos : 0 < Q + RR - tL := by omega
        have hy_hi : Q + RR - tL ≤ 10 * Q := by dsimp only [Q] at *; omega
        have hl := logInt_Q_sound hy_pos hy_hi
        have hle : 1 + R - t ≤ ((Q + RR - tL : Int) : ℝ) / (Q : ℝ) := by
          push_cast; rw [sub_div, add_div, div_self (ne_of_gt Q_pos)]; linarith
        have hlog := Real.log_le_log htR_pos hle
        refine ⟨0, by norm_num, by norm_num, ?_⟩
        have h1 : (S : ℝ) * Real.log (1 + R - t) ≤ ((logInt (Q + RR - tL).toNat Q_nat).2 : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hlog (le_of_lt S_pos)) hl.2
        have h2 := mul_le_mul_of_nonneg_left h1 hw3R
        simp only [Int.cast_mul]; linarith
    · simp only [hc1, ite_false] at hok ⊢
      set y0 : Int := Q2 + 2 * RR - (tL + tR)
      by_cases hc3 : y0 ≤ 0
      · simp only [hc3, ite_true] at hok; cases hok
      · simp only [hc3, ite_false]
        have hy0_pos : 0 < y0 := by omega
        have hy0_hi : y0 ≤ 20 * Q := by dsimp only [y0, Q, Q2] at *; omega
        have hl := logInt_Q2_sound hy0_pos hy0_hi
        have hy0R_pos : (0 : ℝ) < (y0 : ℝ) / (Q2 : ℝ) := div_pos (by exact_mod_cast hy0_pos) Q2_pos
        have hle : 1 + R - t ≤ (y0 : ℝ) / (Q2 : ℝ) - (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by
          have hQne : (Q : ℝ) ≠ 0 := ne_of_gt Q_pos
          have heq : (y0 : ℝ) / (Q2 : ℝ) - (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) =
              1 + (RR : ℝ) / (Q : ℝ) - t := by
            dsimp only [y0]; push_cast; rw [Q2_eq]; field_simp; ring
          linarith
        have htan := log_le_tangent htR_pos hy0R_pos
        let dB : ℝ := -((S : ℝ) * ((w3 : ℝ) / ((y0 : ℝ) / (Q2 : ℝ))))
        have hdB_eq : -dB = ((w3 * Q2 * S : Int) : ℝ) / (y0 : ℝ) := by
          dsimp only [dB]; push_cast; field_simp
        have hlo := divFloor_le_div (a := w3 * Q2 * S) (b := y0) hy0_pos
        have hhi := div_le_divCeil (a := w3 * Q2 * S) (b := y0) hy0_pos
        refine ⟨dB, by simp only [Int.cast_neg]; linarith, by simp only [Int.cast_neg]; linarith, ?_⟩
        have hlog_le : Real.log (1 + R - t) ≤ Real.log ((y0 : ℝ) / (Q2 : ℝ)) -
            (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) / ((y0 : ℝ) / (Q2 : ℝ)) := by
          have h1 : (1 + R - t - (y0 : ℝ) / (Q2 : ℝ)) / ((y0 : ℝ) / (Q2 : ℝ)) ≤
              (-(t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ))) / ((y0 : ℝ) / (Q2 : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hy0R_pos)
          linarith [neg_div ((y0 : ℝ) / (Q2 : ℝ)) (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ))]
        have hS3 : (S : ℝ) * ((w3 : ℝ) * Real.log (1 + R - t)) ≤
            (w3 : ℝ) * ((S : ℝ) * Real.log ((y0 : ℝ) / (Q2 : ℝ))) +
            dB * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by
          have hSw : 0 ≤ (S : ℝ) * (w3 : ℝ) := mul_nonneg (le_of_lt S_pos) hw3R
          have hm := mul_le_mul_of_nonneg_left hlog_le hSw
          have hring : (S : ℝ) * (w3 : ℝ) * (Real.log ((y0 : ℝ) / (Q2 : ℝ)) -
              (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) / ((y0 : ℝ) / (Q2 : ℝ))) =
              (w3 : ℝ) * ((S : ℝ) * Real.log ((y0 : ℝ) / (Q2 : ℝ))) +
              dB * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by dsimp only [dB]; ring
          have hringL : (S : ℝ) * ((w3 : ℝ) * Real.log (1 + R - t)) =
              (S : ℝ) * (w3 : ℝ) * Real.log (1 + R - t) := by ring
          linarith
        have hw_hl := mul_le_mul_of_nonneg_left hl.2 hw3R
        simp only [Int.cast_mul]; linarith

private lemma stepW1Coup_sound {w1 t2 am2 m0i b2 R2 s2 : Int}
    (hw1 : 0 ≤ w1) (ht2 : t2 ≤ 2 * Q) (ham : am2 ≤ 4 * Q)
    (ham_eq : am2 = 2 * m0i - b2 - R2 - s2)
    (hok : (stepW1Coup w1 t2 am2).1 = true)
    {a b R s t : ℝ} (hta_pos : 0 < t + a) (hsum : a + b + R + s ≤ (m0i : ℝ) / (Q : ℝ)) :
    ∃ inv1 : ℝ,
      ((stepW1Coup w1 t2 am2).2.2.1 : ℝ) ≤ inv1 ∧
      inv1 ≤ ((stepW1Coup w1 t2 am2).2.2.2 : ℝ) ∧
      (S : ℝ) * ((w1 : ℝ) * Real.log (t + a)) ≤
        ((stepW1Coup w1 t2 am2).2.1 : ℝ) +
          inv1 * ((t - (t2 : ℝ) / (Q2 : ℝ)) - (b - (b2 : ℝ) / (Q2 : ℝ)) -
                  (R - (R2 : ℝ) / (Q2 : ℝ)) - (s - (s2 : ℝ) / (Q2 : ℝ))) := by
  have hw1R : (0 : ℝ) ≤ (w1 : ℝ) := by exact_mod_cast hw1
  unfold stepW1Coup at hok ⊢
  by_cases hwz : w1 = 0
  · simp only [beq_iff_eq.mpr hwz, ite_true]
    exact ⟨0, by norm_num, by norm_num, by simp [hwz]⟩
  · simp only [beq_false_of_ne hwz, Bool.false_eq_true, ite_false] at hok ⊢
    set y0 : Int := t2 + am2
    by_cases hc : y0 ≤ 0
    · simp only [hc, ite_true] at hok; cases hok
    · simp only [hc, ite_false]
      have hy0_pos : 0 < y0 := by omega
      have hy0_hi : y0 ≤ 20 * Q := by dsimp only [y0, Q] at *; omega
      have hl := logInt_Q2_sound hy0_pos hy0_hi
      have hy0R_pos : (0 : ℝ) < (y0 : ℝ) / (Q2 : ℝ) := div_pos (by exact_mod_cast hy0_pos) Q2_pos
      have hta_le : t + a ≤ (y0 : ℝ) / (Q2 : ℝ) +
          ((t - (t2 : ℝ) / (Q2 : ℝ)) - (b - (b2 : ℝ) / (Q2 : ℝ)) -
           (R - (R2 : ℝ) / (Q2 : ℝ)) - (s - (s2 : ℝ) / (Q2 : ℝ))) := by
        have heq : (y0 : ℝ) / (Q2 : ℝ) +
            ((t - (t2 : ℝ) / (Q2 : ℝ)) - (b - (b2 : ℝ) / (Q2 : ℝ)) -
             (R - (R2 : ℝ) / (Q2 : ℝ)) - (s - (s2 : ℝ) / (Q2 : ℝ))) =
            t + ((m0i : ℝ) / (Q : ℝ) - b - R - s) := by
          dsimp only [y0]; rw [ham_eq, Q2_eq]; push_cast; ring
        linarith
      have htan := log_le_tangent hta_pos hy0R_pos
      let inv1 : ℝ := (S : ℝ) * ((w1 : ℝ) / ((y0 : ℝ) / (Q2 : ℝ)))
      have hinv1_eq : inv1 = ((w1 * Q2 * S : Int) : ℝ) / (y0 : ℝ) := by
        dsimp only [inv1]; push_cast; field_simp
      have hlo := divFloor_le_div (a := w1 * Q2 * S) (b := y0) hy0_pos
      have hhi := div_le_divCeil (a := w1 * Q2 * S) (b := y0) hy0_pos
      refine ⟨inv1, by linarith, by linarith, ?_⟩
      have hlog_le : Real.log (t + a) ≤ Real.log ((y0 : ℝ) / (Q2 : ℝ)) +
          ((t - (t2 : ℝ) / (Q2 : ℝ)) - (b - (b2 : ℝ) / (Q2 : ℝ)) -
           (R - (R2 : ℝ) / (Q2 : ℝ)) - (s - (s2 : ℝ) / (Q2 : ℝ))) / ((y0 : ℝ) / (Q2 : ℝ)) := by
        have h1 : (t + a - (y0 : ℝ) / (Q2 : ℝ)) / ((y0 : ℝ) / (Q2 : ℝ)) ≤
            ((t - (t2 : ℝ) / (Q2 : ℝ)) - (b - (b2 : ℝ) / (Q2 : ℝ)) -
             (R - (R2 : ℝ) / (Q2 : ℝ)) - (s - (s2 : ℝ) / (Q2 : ℝ))) / ((y0 : ℝ) / (Q2 : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hy0R_pos)
        linarith
      have hS1 : (S : ℝ) * ((w1 : ℝ) * Real.log (t + a)) ≤
          (w1 : ℝ) * ((S : ℝ) * Real.log ((y0 : ℝ) / (Q2 : ℝ))) +
          inv1 * ((t - (t2 : ℝ) / (Q2 : ℝ)) - (b - (b2 : ℝ) / (Q2 : ℝ)) -
                  (R - (R2 : ℝ) / (Q2 : ℝ)) - (s - (s2 : ℝ) / (Q2 : ℝ))) := by
        have hSw : 0 ≤ (S : ℝ) * (w1 : ℝ) := mul_nonneg (le_of_lt S_pos) hw1R
        have hm := mul_le_mul_of_nonneg_left hlog_le hSw
        have hring : (S : ℝ) * (w1 : ℝ) * (Real.log ((y0 : ℝ) / (Q2 : ℝ)) +
            ((t - (t2 : ℝ) / (Q2 : ℝ)) - (b - (b2 : ℝ) / (Q2 : ℝ)) -
             (R - (R2 : ℝ) / (Q2 : ℝ)) - (s - (s2 : ℝ) / (Q2 : ℝ))) / ((y0 : ℝ) / (Q2 : ℝ))) =
            (w1 : ℝ) * ((S : ℝ) * Real.log ((y0 : ℝ) / (Q2 : ℝ))) +
            inv1 * ((t - (t2 : ℝ) / (Q2 : ℝ)) - (b - (b2 : ℝ) / (Q2 : ℝ)) -
                    (R - (R2 : ℝ) / (Q2 : ℝ)) - (s - (s2 : ℝ) / (Q2 : ℝ))) := by
          dsimp only [inv1]; ring
        have hringL : (S : ℝ) * ((w1 : ℝ) * Real.log (t + a)) =
            (S : ℝ) * (w1 : ℝ) * Real.log (t + a) := by ring
        linarith
      have hw_hl := mul_le_mul_of_nonneg_left hl.2 hw1R
      simp only [Int.cast_mul]; linarith

private lemma stepW2Coup_sound {w2 bL bR tL tR : Int}
    (hw2 : 0 ≤ w2) (hbL0 : 0 ≤ bL) (hbLR : bL ≤ bR) (hbR1 : bR ≤ Q)
    (htL_lo : -Q ≤ tL) (htLR : tL < tR) (htR_hi : tR ≤ Q)
    (hok : (stepW2Coup w2 bL bR (bL + bR) tL tR (tL + tR)).1 = true)
    {b t : ℝ} (htb_pos : 0 < |t - b|)
    (hbL : (bL : ℝ) / (Q : ℝ) ≤ b) (hbR : b ≤ (bR : ℝ) / (Q : ℝ))
    (htL : (tL : ℝ) / (Q : ℝ) ≤ t) (htR : t ≤ (tR : ℝ) / (Q : ℝ)) :
    ∃ dBt dBb : ℝ,
      ((stepW2Coup w2 bL bR (bL + bR) tL tR (tL + tR)).2.2.1 : ℝ) ≤ dBt ∧
      dBt ≤ ((stepW2Coup w2 bL bR (bL + bR) tL tR (tL + tR)).2.2.2.1 : ℝ) ∧
      ((stepW2Coup w2 bL bR (bL + bR) tL tR (tL + tR)).2.2.2.2.1 : ℝ) ≤ dBb ∧
      dBb ≤ ((stepW2Coup w2 bL bR (bL + bR) tL tR (tL + tR)).2.2.2.2.2 : ℝ) ∧
      (S : ℝ) * ((w2 : ℝ) * Real.log |t - b|) ≤
        ((stepW2Coup w2 bL bR (bL + bR) tL tR (tL + tR)).2.1 : ℝ) +
          dBt * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) +
          dBb * (b - ((bL + bR : Int) : ℝ) / (Q2 : ℝ)) := by
  have hw2R : (0 : ℝ) ≤ (w2 : ℝ) := by exact_mod_cast hw2
  unfold stepW2Coup at hok ⊢
  by_cases hwz : w2 = 0
  · simp only [beq_iff_eq.mpr hwz, ite_true]
    exact ⟨0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp [hwz]⟩
  · simp only [beq_false_of_ne hwz, Bool.false_eq_true, ite_false] at hok ⊢
    by_cases hc1 : tR ≤ bL ∧ (bL + bR) - (tL + tR) > 0
    · have hb1 : (decide (tR ≤ bL) && decide ((bL + bR) - (tL + tR) > 0)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hc1
      simp only [hb1, ite_true]
      set y0 : Int := (bL + bR) - (tL + tR)
      have hy0_pos : 0 < y0 := hc1.2
      have hy0_hi : y0 ≤ 20 * Q := by dsimp only [y0, Q] at *; omega
      have hl := logInt_Q2_sound hy0_pos hy0_hi
      have hy0R_pos : (0 : ℝ) < (y0 : ℝ) / (Q2 : ℝ) := div_pos (by exact_mod_cast hy0_pos) Q2_pos
      have ht_le_b : t ≤ b :=
        le_trans htR (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hc1.1) (le_of_lt Q_pos)) hbL)
      have habs_eq : |t - b| = (y0 : ℝ) / (Q2 : ℝ) + (b - ((bL + bR : Int) : ℝ) / (Q2 : ℝ)) -
          (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by
        rw [abs_of_nonpos (by linarith)]
        dsimp only [y0]; push_cast; ring
      have htan := log_le_tangent htb_pos hy0R_pos
      let inv2 : ℝ := (S : ℝ) * ((w2 : ℝ) / ((y0 : ℝ) / (Q2 : ℝ)))
      have hinv2_eq : inv2 = ((w2 * Q2 * S : Int) : ℝ) / (y0 : ℝ) := by
        dsimp only [inv2]; push_cast; field_simp
      have hlo := divFloor_le_div (a := w2 * Q2 * S) (b := y0) hy0_pos
      have hhi := div_le_divCeil (a := w2 * Q2 * S) (b := y0) hy0_pos
      refine ⟨-inv2, inv2, by simp only [Int.cast_neg]; linarith, by simp only [Int.cast_neg]; linarith,
              by linarith, by linarith, ?_⟩
      have hlog_le : Real.log |t - b| ≤ Real.log ((y0 : ℝ) / (Q2 : ℝ)) +
          ((b - ((bL + bR : Int) : ℝ) / (Q2 : ℝ)) - (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ))) /
            ((y0 : ℝ) / (Q2 : ℝ)) := by
        have h1 : |t - b| - (y0 : ℝ) / (Q2 : ℝ) =
            (b - ((bL + bR : Int) : ℝ) / (Q2 : ℝ)) - (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by linarith
        rw [← h1]; exact htan
      have hS2 : (S : ℝ) * ((w2 : ℝ) * Real.log |t - b|) ≤
          (w2 : ℝ) * ((S : ℝ) * Real.log ((y0 : ℝ) / (Q2 : ℝ))) +
          (-inv2) * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) +
          inv2 * (b - ((bL + bR : Int) : ℝ) / (Q2 : ℝ)) := by
        have hSw : 0 ≤ (S : ℝ) * (w2 : ℝ) := mul_nonneg (le_of_lt S_pos) hw2R
        have hm := mul_le_mul_of_nonneg_left hlog_le hSw
        have hring : (S : ℝ) * (w2 : ℝ) * (Real.log ((y0 : ℝ) / (Q2 : ℝ)) +
            ((b - ((bL + bR : Int) : ℝ) / (Q2 : ℝ)) - (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ))) /
              ((y0 : ℝ) / (Q2 : ℝ))) =
            (w2 : ℝ) * ((S : ℝ) * Real.log ((y0 : ℝ) / (Q2 : ℝ))) +
            (-inv2) * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) +
            inv2 * (b - ((bL + bR : Int) : ℝ) / (Q2 : ℝ)) := by dsimp only [inv2]; ring
        have hringL : (S : ℝ) * ((w2 : ℝ) * Real.log |t - b|) =
            (S : ℝ) * (w2 : ℝ) * Real.log |t - b| := by ring
        linarith
      have hw_hl := mul_le_mul_of_nonneg_left hl.2 hw2R
      simp only [Int.cast_mul]; linarith
    · have hb1 : (decide (tR ≤ bL) && decide ((bL + bR) - (tL + tR) > 0)) = false := by
        rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; tauto
      simp only [hb1, Bool.false_eq_true, ite_false] at hok ⊢
      by_cases hc2 : tL ≥ bR ∧ (tL + tR) - (bL + bR) > 0
      · have hb2 : (decide (tL ≥ bR) && decide ((tL + tR) - (bL + bR) > 0)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hc2
        simp only [hb2, ite_true]
        set y0 : Int := (tL + tR) - (bL + bR)
        have hy0_pos : 0 < y0 := hc2.2
        have hy0_hi : y0 ≤ 20 * Q := by dsimp only [y0, Q] at *; omega
        have hl := logInt_Q2_sound hy0_pos hy0_hi
        have hy0R_pos : (0 : ℝ) < (y0 : ℝ) / (Q2 : ℝ) := div_pos (by exact_mod_cast hy0_pos) Q2_pos
        have hb_le_t : b ≤ t :=
          le_trans hbR (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hc2.1) (le_of_lt Q_pos)) htL)
        have habs_eq : |t - b| = (y0 : ℝ) / (Q2 : ℝ) + (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) -
            (b - ((bL + bR : Int) : ℝ) / (Q2 : ℝ)) := by
          rw [abs_of_nonneg (by linarith)]
          dsimp only [y0]; push_cast; ring
        have htan := log_le_tangent htb_pos hy0R_pos
        let inv2 : ℝ := (S : ℝ) * ((w2 : ℝ) / ((y0 : ℝ) / (Q2 : ℝ)))
        have hinv2_eq : inv2 = ((w2 * Q2 * S : Int) : ℝ) / (y0 : ℝ) := by
          dsimp only [inv2]; push_cast; field_simp
        have hlo := divFloor_le_div (a := w2 * Q2 * S) (b := y0) hy0_pos
        have hhi := div_le_divCeil (a := w2 * Q2 * S) (b := y0) hy0_pos
        refine ⟨inv2, -inv2, by linarith, by linarith,
                by simp only [Int.cast_neg]; linarith, by simp only [Int.cast_neg]; linarith, ?_⟩
        have hlog_le : Real.log |t - b| ≤ Real.log ((y0 : ℝ) / (Q2 : ℝ)) +
            ((t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) - (b - ((bL + bR : Int) : ℝ) / (Q2 : ℝ))) /
              ((y0 : ℝ) / (Q2 : ℝ)) := by
          have h1 : |t - b| - (y0 : ℝ) / (Q2 : ℝ) =
              (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) - (b - ((bL + bR : Int) : ℝ) / (Q2 : ℝ)) := by linarith
          rw [← h1]; exact htan
        have hS2 : (S : ℝ) * ((w2 : ℝ) * Real.log |t - b|) ≤
            (w2 : ℝ) * ((S : ℝ) * Real.log ((y0 : ℝ) / (Q2 : ℝ))) +
            inv2 * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) +
            (-inv2) * (b - ((bL + bR : Int) : ℝ) / (Q2 : ℝ)) := by
          have hSw : 0 ≤ (S : ℝ) * (w2 : ℝ) := mul_nonneg (le_of_lt S_pos) hw2R
          have hm := mul_le_mul_of_nonneg_left hlog_le hSw
          have hring : (S : ℝ) * (w2 : ℝ) * (Real.log ((y0 : ℝ) / (Q2 : ℝ)) +
              ((t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) - (b - ((bL + bR : Int) : ℝ) / (Q2 : ℝ))) /
                ((y0 : ℝ) / (Q2 : ℝ))) =
              (w2 : ℝ) * ((S : ℝ) * Real.log ((y0 : ℝ) / (Q2 : ℝ))) +
              inv2 * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) +
              (-inv2) * (b - ((bL + bR : Int) : ℝ) / (Q2 : ℝ)) := by dsimp only [inv2]; ring
          have hringL : (S : ℝ) * ((w2 : ℝ) * Real.log |t - b|) =
              (S : ℝ) * (w2 : ℝ) * Real.log |t - b| := by ring
          linarith
        have hw_hl := mul_le_mul_of_nonneg_left hl.2 hw2R
        simp only [Int.cast_mul]; linarith
      · have hb2 : (decide (tL ≥ bR) && decide ((tL + tR) - (bL + bR) > 0)) = false := by
          rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; tauto
        simp only [hb2, Bool.false_eq_true, ite_false] at hok ⊢
        set dm : Int := if tR - bL ≥ bR - tL then tR - bL else bR - tL
        by_cases hdm : dm ≤ 0
        · simp only [hdm, ite_true] at hok; cases hok
        · simp only [hdm, ite_false]
          have hdm_pos : 0 < dm := by omega
          have hdm_hi : dm ≤ 10 * Q := by dsimp only [dm, Q] at *; split_ifs <;> omega
          have hl := logInt_Q_sound hdm_pos hdm_hi
          have habs_le : |t - b| ≤ (dm : ℝ) / (Q : ℝ) := by
            have h1 : t - b ≤ ((tR - bL : Int) : ℝ) / (Q : ℝ) := by push_cast; rw [sub_div]; linarith
            have h2 : b - t ≤ ((bR - tL : Int) : ℝ) / (Q : ℝ) := by push_cast; rw [sub_div]; linarith
            have hdm1 : ((tR - bL : Int) : ℝ) / (Q : ℝ) ≤ (dm : ℝ) / (Q : ℝ) :=
              div_le_div_of_nonneg_right (by dsimp only [dm]; split_ifs <;> exact_mod_cast (by omega)) (le_of_lt Q_pos)
            have hdm2 : ((bR - tL : Int) : ℝ) / (Q : ℝ) ≤ (dm : ℝ) / (Q : ℝ) :=
              div_le_div_of_nonneg_right (by dsimp only [dm]; split_ifs <;> exact_mod_cast (by omega)) (le_of_lt Q_pos)
            rw [abs_le]; constructor <;> linarith
          have hlog := Real.log_le_log htb_pos habs_le
          refine ⟨0, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
          have h1 : (S : ℝ) * Real.log |t - b| ≤ ((logInt dm.toNat Q_nat).2 : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_left hlog (le_of_lt S_pos)) hl.2
          have h2 := mul_le_mul_of_nonneg_left h1 hw2R
          simp only [Int.cast_mul]; linarith

private lemma stepW3Coup_sound {w3 R2 t2 : Int}
    (hw3 : 0 ≤ w3) (hR2 : R2 ≤ 2 * Q) (ht2 : -2 * Q ≤ t2)
    (hok : (stepW3Coup w3 R2 t2).1 = true)
    {R t : ℝ} (htR_pos : 0 < 1 + R - t) :
    ∃ inv3 : ℝ,
      ((stepW3Coup w3 R2 t2).2.2.1 : ℝ) ≤ inv3 ∧
      inv3 ≤ ((stepW3Coup w3 R2 t2).2.2.2 : ℝ) ∧
      (S : ℝ) * ((w3 : ℝ) * Real.log (1 + R - t)) ≤
        ((stepW3Coup w3 R2 t2).2.1 : ℝ) +
          inv3 * ((R - (R2 : ℝ) / (Q2 : ℝ)) - (t - (t2 : ℝ) / (Q2 : ℝ))) := by
  have hw3R : (0 : ℝ) ≤ (w3 : ℝ) := by exact_mod_cast hw3
  unfold stepW3Coup at hok ⊢
  by_cases hwz : w3 = 0
  · simp only [beq_iff_eq.mpr hwz, ite_true]
    exact ⟨0, by norm_num, by norm_num, by simp [hwz]⟩
  · simp only [beq_false_of_ne hwz, Bool.false_eq_true, ite_false] at hok ⊢
    set y0 : Int := Q2 + R2 - t2
    by_cases hc : y0 ≤ 0
    · simp only [hc, ite_true] at hok; cases hok
    · simp only [hc, ite_false]
      have hy0_pos : 0 < y0 := by omega
      have hy0_hi : y0 ≤ 20 * Q := by dsimp only [y0, Q, Q2] at *; omega
      have hl := logInt_Q2_sound hy0_pos hy0_hi
      have hy0R_pos : (0 : ℝ) < (y0 : ℝ) / (Q2 : ℝ) := div_pos (by exact_mod_cast hy0_pos) Q2_pos
      have heq : 1 + R - t = (y0 : ℝ) / (Q2 : ℝ) + (R - (R2 : ℝ) / (Q2 : ℝ)) -
          (t - (t2 : ℝ) / (Q2 : ℝ)) := by
        have hQ2ne : (Q2 : ℝ) ≠ 0 := ne_of_gt Q2_pos
        dsimp only [y0]; push_cast; field_simp; ring
      have htan := log_le_tangent htR_pos hy0R_pos
      let inv3 : ℝ := (S : ℝ) * ((w3 : ℝ) / ((y0 : ℝ) / (Q2 : ℝ)))
      have hinv3_eq : inv3 = ((w3 * Q2 * S : Int) : ℝ) / (y0 : ℝ) := by
        dsimp only [inv3]; push_cast; field_simp
      have hlo := divFloor_le_div (a := w3 * Q2 * S) (b := y0) hy0_pos
      have hhi := div_le_divCeil (a := w3 * Q2 * S) (b := y0) hy0_pos
      refine ⟨inv3, by linarith, by linarith, ?_⟩
      have hlog_le : Real.log (1 + R - t) ≤ Real.log ((y0 : ℝ) / (Q2 : ℝ)) +
          ((R - (R2 : ℝ) / (Q2 : ℝ)) - (t - (t2 : ℝ) / (Q2 : ℝ))) / ((y0 : ℝ) / (Q2 : ℝ)) := by
        have h1 : 1 + R - t - (y0 : ℝ) / (Q2 : ℝ) =
            (R - (R2 : ℝ) / (Q2 : ℝ)) - (t - (t2 : ℝ) / (Q2 : ℝ)) := by linarith
        rw [← h1]; exact htan
      have hS3 : (S : ℝ) * ((w3 : ℝ) * Real.log (1 + R - t)) ≤
          (w3 : ℝ) * ((S : ℝ) * Real.log ((y0 : ℝ) / (Q2 : ℝ))) +
          inv3 * ((R - (R2 : ℝ) / (Q2 : ℝ)) - (t - (t2 : ℝ) / (Q2 : ℝ))) := by
        have hSw : 0 ≤ (S : ℝ) * (w3 : ℝ) := mul_nonneg (le_of_lt S_pos) hw3R
        have hm := mul_le_mul_of_nonneg_left hlog_le hSw
        have hring : (S : ℝ) * (w3 : ℝ) * (Real.log ((y0 : ℝ) / (Q2 : ℝ)) +
            ((R - (R2 : ℝ) / (Q2 : ℝ)) - (t - (t2 : ℝ) / (Q2 : ℝ))) / ((y0 : ℝ) / (Q2 : ℝ))) =
            (w3 : ℝ) * ((S : ℝ) * Real.log ((y0 : ℝ) / (Q2 : ℝ))) +
            inv3 * ((R - (R2 : ℝ) / (Q2 : ℝ)) - (t - (t2 : ℝ) / (Q2 : ℝ))) := by
          dsimp only [inv3]; ring
        have hringL : (S : ℝ) * ((w3 : ℝ) * Real.log (1 + R - t)) =
            (S : ℝ) * (w3 : ℝ) * Real.log (1 + R - t) := by ring
        linarith
      have hw_hl := mul_le_mul_of_nonneg_left hl.2 hw3R
      simp only [Int.cast_mul]; linarith

private lemma prod_abs_le {B x M d : ℝ} (hB : |B| ≤ M) (hx : |x| ≤ d) : B * x ≤ M * d := by
  have h1 : B * x ≤ |B * x| := le_abs_self _
  rw [abs_mul] at h1
  have h2 : |B| * |x| ≤ M * d := mul_le_mul hB hx (abs_nonneg x) (le_trans (abs_nonneg B) hB)
  linarith

private lemma mid_dist_le {xL xR : Int} {x : ℝ}
    (hlo : (xL : ℝ) / (Q : ℝ) ≤ x) (hhi : x ≤ (xR : ℝ) / (Q : ℝ)) :
    |x - ((xL + xR : Int) : ℝ) / (Q2 : ℝ)| ≤ ((xR - xL : Int) : ℝ) / (Q2 : ℝ) := by
  rw [Q2_eq, abs_le]; push_cast
  have h1 : ((xL : ℝ) + (xR : ℝ)) / (2 * (Q : ℝ)) = ((xL : ℝ) / (Q : ℝ) + (xR : ℝ) / (Q : ℝ)) / 2 := by ring
  have h2 : ((xR : ℝ) - (xL : ℝ)) / (2 * (Q : ℝ)) = ((xR : ℝ) / (Q : ℝ) - (xL : ℝ) / (Q : ℝ)) / 2 := by ring
  rw [h1, h2]
  constructor <;> linarith

private lemma checkCellMono_sound {p : LeafParams} {tL tR A_hi Bt_lo Bt_hi pen : Int}
    (hm0_hi : p.m0i ≤ 2 * Q) (hbL0 : 0 ≤ p.bL) (hbR1 : p.bR ≤ Q) (hRL0 : 0 ≤ p.RL)
    (hRR1 : p.RR ≤ Q) (hsL0 : 0 ≤ p.sL)
    (hw10 : 0 ≤ p.w1) (hw20 : 0 ≤ p.w2) (hw30 : 0 ≤ p.w3)
    (htL_lo : -Q ≤ tL) (htLR : tL < tR) (htR_hi : tR ≤ Q)
    (hcell : checkCellMono p tL tR (tL + tR) (tR - tL) A_hi Bt_lo Bt_hi pen = true)
    {a b R s t Bt0 blkSum penVal : ℝ}
    (hbL : (p.bL : ℝ) / (Q : ℝ) ≤ b) (hbR : b ≤ (p.bR : ℝ) / (Q : ℝ))
    (hRL : (p.RL : ℝ) / (Q : ℝ) ≤ R) (hRR : R ≤ (p.RR : ℝ) / (Q : ℝ))
    (hsL : (p.sL : ℝ) / (Q : ℝ) ≤ s) (hsR : s ≤ (p.sR : ℝ) / (Q : ℝ))
    (hsum : a + b + R + s ≤ (p.m0i : ℝ) / (Q : ℝ))
    (htL : (tL : ℝ) / (Q : ℝ) ≤ t) (htR : t ≤ (tR : ℝ) / (Q : ℝ))
    (hta_pos : 0 < t + a) (htb_pos : 0 < |t - b|) (htR_pos : 0 < 1 + R - t)
    (hBt0_lo : (Bt_lo : ℝ) ≤ Bt0) (hBt0_hi : Bt0 ≤ (Bt_hi : ℝ))
    (hblk_t : (S : ℝ) * blkSum ≤ (A_hi : ℝ) + Bt0 * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)))
    (hpen_nn : (0 : ℝ) ≤ (pen : ℝ)) (hpen_s : penVal ≤ (pen : ℝ) * s) :
    (S : ℝ) * ((p.w1 : ℝ) * Real.log (t + a)) + (S : ℝ) * ((p.w2 : ℝ) * Real.log |t - b|) +
      (S : ℝ) * ((p.w3 : ℝ) * Real.log (1 + R - t)) + (S : ℝ) * blkSum + (S : ℝ) * penVal < 0 := by
  unfold checkCellMono at hcell
  dsimp only at hcell
  set a_max : Int := p.m0i - p.bL - p.RL - p.sL
  generalize hs1_eq : stepW1Mono p.w1 tL tR (tL + tR) a_max = s1 at hcell
  rcases s1 with ⟨ok1, dA1, dBtL1, dBtH1⟩
  cases ok1
  · simp at hcell
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hcell
  generalize hs2_eq : stepW2Mono p.w2 p.bL p.bR tL tR (tL + tR) = s2 at hcell
  rcases s2 with ⟨ok2, dA2, dBtL2, dBtH2⟩
  cases ok2
  · simp at hcell
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hcell
  generalize hs3_eq : stepW3Mono p.w3 p.RR tL tR (tL + tR) = s3 at hcell
  rcases s3 with ⟨ok3, dA3, dBtL3, dBtH3⟩
  cases ok3
  · simp at hcell
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hcell
  rw [decide_eq_true_eq] at hcell
  have ha_le : a ≤ (a_max : ℝ) / (Q : ℝ) := by
    dsimp only [a_max]; push_cast; simp only [sub_div]; linarith
  obtain ⟨dB1, hd1L, hd1H, hw1_in⟩ :=
    stepW1Mono_sound hw10 htL_lo htLR htR_hi (by dsimp only [a_max]; omega) (by rw [hs1_eq]) hta_pos ha_le htR
  rw [hs1_eq] at hd1L hd1H hw1_in
  obtain ⟨dB2, hd2L, hd2H, hw2_in⟩ :=
    stepW2Mono_sound hw20 hbL0 hbR1 htL_lo htLR htR_hi (by rw [hs2_eq]) htb_pos hbL hbR htL htR
  rw [hs2_eq] at hd2L hd2H hw2_in
  obtain ⟨dB3, hd3L, hd3H, hw3_in⟩ :=
    stepW3Mono_sound hw30 hRR1 htL_lo htLR (by rw [hs3_eq]) htR_pos hRR htL
  rw [hs3_eq] at hd3L hd3H hw3_in
  dsimp only at hd1L hd1H hw1_in hd2L hd2H hw2_in hd3L hd3H hw3_in
  have hpen_bd : (S : ℝ) * penVal ≤ ((divCeil (pen * p.sR * S) Q : Int) : ℝ) := by
    have hc := div_le_divCeil (a := pen * p.sR * S) (b := Q) (by decide : (0 : Int) < Q)
    simp only [Int.cast_mul] at hc
    have hps : penVal ≤ (pen : ℝ) * ((p.sR : ℝ) / (Q : ℝ)) :=
      le_trans hpen_s (mul_le_mul_of_nonneg_left hsR hpen_nn)
    have h1 := mul_le_mul_of_nonneg_left hps (le_of_lt S_pos)
    have h2 : (S : ℝ) * ((pen : ℝ) * ((p.sR : ℝ) / (Q : ℝ))) =
        (pen : ℝ) * (p.sR : ℝ) * (S : ℝ) / (Q : ℝ) := by ring
    linarith
  set A1 := A_hi + divCeil (pen * p.sR * S) Q + dA1 + dA2 + dA3
  set BtL := Bt_lo + dBtL1 + dBtL2 + dBtL3
  set BtH := Bt_hi + dBtH1 + dBtH2 + dBtH3
  have hfinalR : (A1 : ℝ) + (absMax BtL BtH : ℝ) * (((tR - tL : Int) : ℝ) / (Q2 : ℝ)) < 0 := by
    have h : (A1 : ℝ) * (Q2 : ℝ) + (absMax BtL BtH : ℝ) * ((tR - tL : Int) : ℝ) < 0 := by exact_mod_cast hcell
    have hdiv := div_neg_of_neg_of_pos h Q2_pos
    have hQ2ne : (Q2 : ℝ) ≠ 0 := ne_of_gt Q2_pos
    have heq : ((A1 : ℝ) * (Q2 : ℝ) + (absMax BtL BtH : ℝ) * ((tR - tL : Int) : ℝ)) / (Q2 : ℝ) =
        (A1 : ℝ) + (absMax BtL BtH : ℝ) * (((tR - tL : Int) : ℝ) / (Q2 : ℝ)) := by field_simp
    linarith
  let Btot := Bt0 + dB1 + dB2 + dB3
  have hBtot_bd : Btot * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) ≤
      (absMax BtL BtH : ℝ) * (((tR - tL : Int) : ℝ) / (Q2 : ℝ)) :=
    prod_abs_le (abs_le_absMax (by dsimp only [BtL, Btot]; simp only [Int.cast_add]; linarith)
                               (by dsimp only [BtH, Btot]; simp only [Int.cast_add]; linarith))
      (mid_dist_le htL htR)
  have hA1_eq : (A1 : ℝ) = (A_hi : ℝ) + ((divCeil (pen * p.sR * S) Q : Int) : ℝ) +
      (dA1 : ℝ) + (dA2 : ℝ) + (dA3 : ℝ) := by dsimp only [A1]; simp only [Int.cast_add]
  have hBt_eq : Btot * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) =
      Bt0 * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) + dB1 * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) +
      dB2 * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) + dB3 * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)) := by
    dsimp only [Btot]; ring
  linarith

private lemma checkCellCoup_sound {p : LeafParams} {tL tR A_hi Bt_lo Bt_hi pen : Int}
    (hm0_hi : p.m0i ≤ 2 * Q) (hbL0 : 0 ≤ p.bL) (hbLR : p.bL ≤ p.bR) (hbR1 : p.bR ≤ Q)
    (hRL0 : 0 ≤ p.RL) (hRLR : p.RL ≤ p.RR) (hRR1 : p.RR ≤ Q)
    (hsL0 : 0 ≤ p.sL) (hsLR : p.sL ≤ p.sR)
    (hw10 : 0 ≤ p.w1) (hw20 : 0 ≤ p.w2) (hw30 : 0 ≤ p.w3)
    (htL_lo : -Q ≤ tL) (htLR : tL < tR) (htR_hi : tR ≤ Q)
    (hcell : checkCellCoup p tL tR (tL + tR) (tR - tL) A_hi Bt_lo Bt_hi pen = true)
    {a b R s t Bt0 blkSum penVal : ℝ}
    (hbL : (p.bL : ℝ) / (Q : ℝ) ≤ b) (hbR : b ≤ (p.bR : ℝ) / (Q : ℝ))
    (hRL : (p.RL : ℝ) / (Q : ℝ) ≤ R) (hRR : R ≤ (p.RR : ℝ) / (Q : ℝ))
    (hsL : (p.sL : ℝ) / (Q : ℝ) ≤ s) (hsR : s ≤ (p.sR : ℝ) / (Q : ℝ))
    (hsum : a + b + R + s ≤ (p.m0i : ℝ) / (Q : ℝ))
    (htL : (tL : ℝ) / (Q : ℝ) ≤ t) (htR : t ≤ (tR : ℝ) / (Q : ℝ))
    (hta_pos : 0 < t + a) (htb_pos : 0 < |t - b|) (htR_pos : 0 < 1 + R - t)
    (hBt0_lo : (Bt_lo : ℝ) ≤ Bt0) (hBt0_hi : Bt0 ≤ (Bt_hi : ℝ))
    (hblk_t : (S : ℝ) * blkSum ≤ (A_hi : ℝ) + Bt0 * (t - ((tL + tR : Int) : ℝ) / (Q2 : ℝ)))
    (hpen_s : penVal ≤ (pen : ℝ) * s) :
    (S : ℝ) * ((p.w1 : ℝ) * Real.log (t + a)) + (S : ℝ) * ((p.w2 : ℝ) * Real.log |t - b|) +
      (S : ℝ) * ((p.w3 : ℝ) * Real.log (1 + R - t)) + (S : ℝ) * blkSum + (S : ℝ) * penVal < 0 := by
  unfold checkCellCoup at hcell
  dsimp only at hcell
  set b2 := p.bL + p.bR
  set db := p.bR - p.bL
  set R2 := p.RL + p.RR
  set dR := p.RR - p.RL
  set s2 := p.sL + p.sR
  set ds := p.sR - p.sL
  set am2 := 2 * p.m0i - b2 - R2 - s2
  generalize hc1_eq : stepW1Coup p.w1 (tL + tR) am2 = c1 at hcell
  rcases c1 with ⟨ok1, dA1, i1L, i1H⟩
  cases ok1
  · simp at hcell
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hcell
  generalize hc2_eq : stepW2Coup p.w2 p.bL p.bR b2 tL tR (tL + tR) = c2 at hcell
  rcases c2 with ⟨ok2, dA2, dBtL2, dBtH2, dBbL2, dBbH2⟩
  cases ok2
  · simp at hcell
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hcell
  generalize hc3_eq : stepW3Coup p.w3 R2 (tL + tR) = c3 at hcell
  rcases c3 with ⟨ok3, dA3, i3L, i3H⟩
  cases ok3
  · simp at hcell
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hcell
  rw [decide_eq_true_eq] at hcell
  obtain ⟨inv1, hi1L, hi1H, hw1_in⟩ :=
    stepW1Coup_sound (t2 := tL + tR) (am2 := am2) (m0i := p.m0i) (b2 := b2) (R2 := R2) (s2 := s2)
      hw10 (by omega) (by dsimp only [am2, b2, R2, s2]; omega) rfl (by rw [hc1_eq]) hta_pos hsum
  rw [hc1_eq] at hi1L hi1H hw1_in
  obtain ⟨dBt2, dBb2, h2tL, h2tH, h2bL, h2bH, hw2_in⟩ :=
    stepW2Coup_sound hw20 hbL0 hbLR hbR1 htL_lo htLR htR_hi (by rw [hc2_eq]) htb_pos hbL hbR htL htR
  rw [hc2_eq] at h2tL h2tH h2bL h2bH hw2_in
  obtain ⟨inv3, hi3L, hi3H, hw3_in⟩ :=
    stepW3Coup_sound (R2 := R2) (t2 := tL + tR) hw30 (by dsimp only [R2]; omega) (by omega) (by rw [hc3_eq]) htR_pos
  rw [hc3_eq] at hi3L hi3H hw3_in
  dsimp only at hi1L hi1H hw1_in h2tL h2tH h2bL h2bH hw2_in hi3L hi3H hw3_in
  set tm : ℝ := ((tL + tR : Int) : ℝ) / (Q2 : ℝ)
  set bm : ℝ := ((b2 : Int) : ℝ) / (Q2 : ℝ)
  set Rm : ℝ := ((R2 : Int) : ℝ) / (Q2 : ℝ)
  set sm : ℝ := ((s2 : Int) : ℝ) / (Q2 : ℝ)
  have hpen_coup : (S : ℝ) * penVal ≤
      ((divCeil (pen * s2 * S) Q2 : Int) : ℝ) + ((pen * S : Int) : ℝ) * (s - sm) := by
    have hc := div_le_divCeil (a := pen * s2 * S) (b := Q2) (by decide : (0 : Int) < Q2)
    simp only [Int.cast_mul] at hc ⊢
    have hmul := mul_le_mul_of_nonneg_left hpen_s (le_of_lt S_pos)
    have heq : (S : ℝ) * ((pen : ℝ) * s) =
        (pen : ℝ) * (s2 : ℝ) * (S : ℝ) / (Q2 : ℝ) + (pen : ℝ) * (S : ℝ) * (s - sm) := by
      dsimp only [sm]; ring
    linarith
  set A2 := A_hi + divCeil (pen * s2 * S) Q2 + dA1 + dA2 + dA3
  set BtL := Bt_lo + i1L + dBtL2 - i3H
  set BtH := Bt_hi + i1H + dBtH2 - i3L
  set BbL := -i1H + dBbL2
  set BbH := -i1L + dBbH2
  set BRL := -i1H + i3L
  set BRH := -i1L + i3H
  set BsL := pen * S - i1H
  set BsH := pen * S - i1L
  have hfinalR : (A2 : ℝ) + (absMax BtL BtH : ℝ) * (((tR - tL : Int) : ℝ) / (Q2 : ℝ)) +
      (absMax BbL BbH : ℝ) * ((db : ℝ) / (Q2 : ℝ)) +
      (absMax BRL BRH : ℝ) * ((dR : ℝ) / (Q2 : ℝ)) +
      (absMax BsL BsH : ℝ) * ((ds : ℝ) / (Q2 : ℝ)) < 0 := by
    have h : (A2 : ℝ) * (Q2 : ℝ) + (absMax BtL BtH : ℝ) * ((tR - tL : Int) : ℝ) +
        (absMax BbL BbH : ℝ) * (db : ℝ) + (absMax BRL BRH : ℝ) * (dR : ℝ) +
        (absMax BsL BsH : ℝ) * (ds : ℝ) < 0 := by exact_mod_cast hcell
    have hdiv := div_neg_of_neg_of_pos h Q2_pos
    have hQ2ne : (Q2 : ℝ) ≠ 0 := ne_of_gt Q2_pos
    have heq : ((A2 : ℝ) * (Q2 : ℝ) + (absMax BtL BtH : ℝ) * ((tR - tL : Int) : ℝ) +
        (absMax BbL BbH : ℝ) * (db : ℝ) + (absMax BRL BRH : ℝ) * (dR : ℝ) +
        (absMax BsL BsH : ℝ) * (ds : ℝ)) / (Q2 : ℝ) =
        (A2 : ℝ) + (absMax BtL BtH : ℝ) * (((tR - tL : Int) : ℝ) / (Q2 : ℝ)) +
        (absMax BbL BbH : ℝ) * ((db : ℝ) / (Q2 : ℝ)) +
        (absMax BRL BRH : ℝ) * ((dR : ℝ) / (Q2 : ℝ)) +
        (absMax BsL BsH : ℝ) * ((ds : ℝ) / (Q2 : ℝ)) := by field_simp
    linarith
  let Bt_tot := Bt0 + inv1 + dBt2 - inv3
  let Bb_tot := -inv1 + dBb2
  let BR_tot := -inv1 + inv3
  let Bs_tot := ((pen * S : Int) : ℝ) - inv1
  have ht_bd := prod_abs_le (abs_le_absMax (lo := BtL) (hi := BtH) (x := Bt_tot)
      (by dsimp only [BtL, Bt_tot]; simp only [Int.cast_add, Int.cast_sub]; linarith)
      (by dsimp only [BtH, Bt_tot]; simp only [Int.cast_add, Int.cast_sub]; linarith))
    (mid_dist_le htL htR)
  have hb_bd := prod_abs_le (abs_le_absMax (lo := BbL) (hi := BbH) (x := Bb_tot)
      (by dsimp only [BbL, Bb_tot]; simp only [Int.cast_add, Int.cast_neg]; linarith)
      (by dsimp only [BbH, Bb_tot]; simp only [Int.cast_add, Int.cast_neg]; linarith))
    (mid_dist_le hbL hbR)
  have hR_bd := prod_abs_le (abs_le_absMax (lo := BRL) (hi := BRH) (x := BR_tot)
      (by dsimp only [BRL, BR_tot]; simp only [Int.cast_add, Int.cast_neg]; linarith)
      (by dsimp only [BRH, BR_tot]; simp only [Int.cast_add, Int.cast_neg]; linarith))
    (mid_dist_le hRL hRR)
  have hs_bd := prod_abs_le (abs_le_absMax (lo := BsL) (hi := BsH) (x := Bs_tot)
      (by dsimp only [BsL, Bs_tot]; simp only [Int.cast_sub]; linarith)
      (by dsimp only [BsH, Bs_tot]; simp only [Int.cast_sub]; linarith))
    (mid_dist_le hsL hsR)
  have hA2_eq : (A2 : ℝ) = (A_hi : ℝ) + ((divCeil (pen * s2 * S) Q2 : Int) : ℝ) +
      (dA1 : ℝ) + (dA2 : ℝ) + (dA3 : ℝ) := by dsimp only [A2]; simp only [Int.cast_add]
  have hlin_eq : Bt_tot * (t - tm) + Bb_tot * (b - bm) + BR_tot * (R - Rm) + Bs_tot * (s - sm) =
      Bt0 * (t - tm) + inv1 * ((t - tm) - (b - bm) - (R - Rm) - (s - sm)) +
      dBt2 * (t - tm) + dBb2 * (b - bm) + inv3 * ((R - Rm) - (t - tm)) +
      ((pen * S : Int) : ℝ) * (s - sm) := by
    dsimp only [Bt_tot, Bb_tot, BR_tot, Bs_tot]; ring
  linarith

/-- **Main Soundness Theorem for `checkCell`**:
If `checkLeafHeader p = true` and `checkCell p tL tR useC = true`, then for every valid
canonical tuple `(a, b, R, s)` in the leaf box and every `t ∈ [tL/Q, tR/Q]` avoiding
`{-a, b, 1 + R}`, the weighted swept kernel upper bound is strictly negative. -/
theorem checkCell_sound {p : LeafParams} {tL tR : Int} {useC : Bool}
    (hhead : checkLeafHeader p = true) (hcell : checkCell p tL tR useC = true)
    {a b R s t : ℝ} (ha : 1 ≤ a)
    (hbL : (p.bL : ℝ) / (Q : ℝ) ≤ b) (hbR : b ≤ (p.bR : ℝ) / (Q : ℝ))
    (hRL : (p.RL : ℝ) / (Q : ℝ) ≤ R) (hRR : R ≤ (p.RR : ℝ) / (Q : ℝ))
    (hsL : (p.sL : ℝ) / (Q : ℝ) ≤ s) (hsR : s ≤ (p.sR : ℝ) / (Q : ℝ))
    (hsum : a + b + R + s ≤ (p.m0i : ℝ) / (Q : ℝ))
    (htL : (tL : ℝ) / (Q : ℝ) ≤ t) (htR : t ≤ (tR : ℝ) / (Q : ℝ))
    (ht_ne_a : t ≠ -a) (ht_ne_b : t ≠ b) (ht_ne_R : t ≠ 1 + R) :
    (p.w1 : ℝ) * Real.log |t + a| + (p.w2 : ℝ) * Real.log |t - b| +
      (p.w3 : ℝ) * Real.log |1 + R - t| +
      ((blocksToReal p.blocks).map fun blk => blk.2.2 * Ival blk.1 blk.2.1 t).sum +
      sweepPen (blocksToReal p.blocks) b s t * s < 0 := by
  have hhead' := hhead
  simp only [checkLeafHeader, Bool.and_eq_true, decide_eq_true_eq] at hhead'
  rcases hhead' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm0_lo, hm0_hi⟩, hbL0⟩, hbLR⟩, hbR1⟩, hRL0⟩, hRLR⟩, hRR1⟩,
    hsL0⟩, hsLR⟩, hsR1⟩, hw10⟩, hw20⟩, hw30⟩, hblk_chk⟩
  have hblks_bd := checkBlocks_elem_bounds (by omega) hblk_chk
  unfold checkCell at hcell
  have ht_ok : -Q ≤ tL ∧ tL < tR ∧ tR ≤ Q := by
    by_contra h
    have hf : (decide (-Q ≤ tL) && decide (tL < tR) && decide (tR ≤ Q)) = false := by
      rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; tauto
    simp only [hf, Bool.not_false, ite_true] at hcell; cases hcell
  have ht_b : (decide (-Q ≤ tL) && decide (tL < tR) && decide (tR ≤ Q)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨ht_ok.1, ht_ok.2.1⟩, ht_ok.2.2⟩
  simp only [ht_b, Bool.not_true, Bool.false_eq_true, ite_false] at hcell
  generalize heb_eq : evalBlocks tL tR (tL + tR) (tR - tL) p.blocks none 0 0 0 = eb at hcell
  rcases eb with ⟨okB, A_hi, Bt_lo, Bt_hi⟩
  cases okB
  · simp at hcell
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hcell
  obtain ⟨Bt0, hBt0_lo, hBt0_hi, hblk_ineq⟩ := evalBlocks_sound ht_ok.1 ht_ok.2.1 ht_ok.2.2
    p.blocks hblks_bd none trivial 0 0 0 0 ⟨by norm_num, by norm_num⟩ (by rw [heb_eq])
  rw [heb_eq] at hBt0_lo hBt0_hi hblk_ineq
  simp only [zero_add, sub_zero] at hBt0_lo hBt0_hi hblk_ineq
  have hblk_t := hblk_ineq t htL htR
  set pen := getPen p tR
  have hpen_le : sweepPen (blocksToReal p.blocks) b s t ≤ (pen : ℝ) :=
    getPen_sound hhead hbL hsR htR
  have hpen_nn : (0 : ℝ) ≤ (pen : ℝ) := by
    have hvb : ValidBlocks b (blocksToReal p.blocks) := checkBlocks_sound hbR hblk_chk
    have hsp_nn : 0 ≤ sweepPen (blocksToReal p.blocks) b s t := by
      cases hbl : p.blocks with
      | nil => simp [blocksToReal, sweepPen]
      | cons x xs =>
        rcases x with ⟨e0, v0, rho0⟩
        simp only [blocksToReal, List.map_cons, sweepPen]
        split_ifs
        · exact findPenReal_nonneg (hbl ▸ hvb)
        · exact le_refl 0
        · exact le_refl 0
    linarith
  have hs0 : 0 ≤ s := le_trans (div_nonneg (by exact_mod_cast hsL0) (le_of_lt Q_pos)) hsL
  have hpen_s : sweepPen (blocksToReal p.blocks) b s t * s ≤ (pen : ℝ) * s :=
    mul_le_mul_of_nonneg_right hpen_le hs0
  have ht_ge_neg1 : -1 ≤ t := by
    have h1 : (-1 : ℝ) ≤ (tL : ℝ) / (Q : ℝ) := by
      rw [le_div_iff₀ Q_pos]
      have : ((-Q : Int) : ℝ) ≤ (tL : ℝ) := by exact_mod_cast ht_ok.1
      push_cast at this; linarith
    linarith
  have ht_le_1 : t ≤ 1 := by
    have : (tR : ℝ) / (Q : ℝ) ≤ 1 := (div_le_one Q_pos).mpr (by exact_mod_cast ht_ok.2.2)
    linarith
  have hta_pos : 0 < t + a := lt_of_le_of_ne (by linarith) (fun h => ht_ne_a (by linarith))
  have htb_pos : 0 < |t - b| := abs_pos.mpr (sub_ne_zero.mpr ht_ne_b)
  have htR_pos : 0 < 1 + R - t := by
    have hR0 : 0 ≤ R := le_trans (div_nonneg (by exact_mod_cast hRL0) (le_of_lt Q_pos)) hRL
    exact lt_of_le_of_ne (by linarith) (fun h => ht_ne_R (by linarith))
  rw [abs_of_pos hta_pos, abs_of_pos htR_pos]
  suffices hS_neg : (S : ℝ) * ((p.w1 : ℝ) * Real.log (t + a)) +
      (S : ℝ) * ((p.w2 : ℝ) * Real.log |t - b|) +
      (S : ℝ) * ((p.w3 : ℝ) * Real.log (1 + R - t)) +
      (S : ℝ) * ((blocksToReal p.blocks).map fun blk => blk.2.2 * Ival blk.1 blk.2.1 t).sum +
      (S : ℝ) * (sweepPen (blocksToReal p.blocks) b s t * s) < 0 by
    have hmul : (S : ℝ) * ((p.w1 : ℝ) * Real.log (t + a) + (p.w2 : ℝ) * Real.log |t - b| +
        (p.w3 : ℝ) * Real.log (1 + R - t) +
        ((blocksToReal p.blocks).map fun blk => blk.2.2 * Ival blk.1 blk.2.1 t).sum +
        sweepPen (blocksToReal p.blocks) b s t * s) < 0 := by linarith
    nlinarith [S_pos]
  cases useC
  · simp only [Bool.not_false, ite_true] at hcell
    exact checkCellMono_sound hm0_hi hbL0 hbR1 hRL0 hRR1 hsL0 hw10 hw20 hw30
      ht_ok.1 ht_ok.2.1 ht_ok.2.2 hcell hbL hbR hRL hRR hsL hsR hsum htL htR
      hta_pos htb_pos htR_pos hBt0_lo hBt0_hi hblk_t hpen_nn hpen_s
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hcell
    exact checkCellCoup_sound hm0_hi hbL0 hbLR hbR1 hRL0 hRLR hRR1 hsL0 hsLR hw10 hw20 hw30
      ht_ok.1 ht_ok.2.1 ht_ok.2.2 hcell hbL hbR hRL hRR hsL hsR hsum htL htR
      hta_pos htb_pos htR_pos hBt0_lo hBt0_hi hblk_t hpen_s

/-! ### Complete Leaf Contradiction & Box-Split Combinators -/

/-- Predicate asserting that every root `t ∈ [t0/Q, t1/Q]` gives a strictly negative kernel bound. -/
def IntervalNeg (p : LeafParams) (a b R s : ℝ) (t0 t1 : Int) : Prop :=
  ∀ t : ℝ, (t0 : ℝ) / (Q : ℝ) ≤ t → t ≤ (t1 : ℝ) / (Q : ℝ) →
    t ≠ -a → t ≠ b → t ≠ 1 + R →
    (p.w1 : ℝ) * Real.log |t + a| + (p.w2 : ℝ) * Real.log |t - b| +
      (p.w3 : ℝ) * Real.log |1 + R - t| +
      ((blocksToReal p.blocks).map fun blk => blk.2.2 * Ival blk.1 blk.2.1 t).sum +
      sweepPen (blocksToReal p.blocks) b s t * s < 0

/-- Chaining two adjacent verified `t`-intervals `[t0, tM]` and `[tM, t1]`. -/
lemma intervalNeg_trans {p : LeafParams} {a b R s : ℝ} {t0 tM t1 : Int}
    (h1 : IntervalNeg p a b R s t0 tM) (h2 : IntervalNeg p a b R s tM t1) :
    IntervalNeg p a b R s t0 t1 := by
  intro t ht0 ht1 hne1 hne2 hne3
  rcases le_total t ((tM : ℝ) / (Q : ℝ)) with hle | hge
  · exact h1 t ht0 hle hne1 hne2 hne3
  · exact h2 t hge ht1 hne1 hne2 hne3

/-- Soundness of a non-empty chunk `checkCells p t0 (hd :: tl) t1 = true`. -/
lemma checkCells_cons_sound {p : LeafParams} (hhead : checkLeafHeader p = true)
    {t0 t1 : Int} {hd : Int × Bool} {tl : List (Int × Bool)}
    (hchk : checkCells p t0 (hd :: tl) t1 = true)
    {a b R s : ℝ} (ha : 1 ≤ a)
    (hbL : (p.bL : ℝ) / (Q : ℝ) ≤ b) (hbR : b ≤ (p.bR : ℝ) / (Q : ℝ))
    (hRL : (p.RL : ℝ) / (Q : ℝ) ≤ R) (hRR : R ≤ (p.RR : ℝ) / (Q : ℝ))
    (hsL : (p.sL : ℝ) / (Q : ℝ) ≤ s) (hsR : s ≤ (p.sR : ℝ) / (Q : ℝ))
    (hsum : a + b + R + s ≤ (p.m0i : ℝ) / (Q : ℝ)) :
    IntervalNeg p a b R s t0 t1 := by
  induction tl generalizing t0 hd with
  | nil =>
    rcases hd with ⟨tM, useC⟩
    simp only [checkCells, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨hc, rfl⟩
    intro t ht0 ht1 hne1 hne2 hne3
    exact checkCell_sound hhead hc ha hbL hbR hRL hRR hsL hsR hsum ht0 ht1 hne1 hne2 hne3
  | cons hd2 tl2 ih =>
    rcases hd with ⟨tM, useC⟩
    rw [checkCells, Bool.and_eq_true] at hchk
    refine intervalNeg_trans ?_ (ih hchk.2)
    intro t ht0 htM hne1 hne2 hne3
    exact checkCell_sound hhead hchk.1 ha hbL hbR hRL hRR hsL hsR hsum ht0 htM hne1 hne2 hne3

/-- **Leaf Contradiction Theorem (Stage 2)**: combines `checkLeafHeader` + full `[-Q, Q]`
    `IntervalNeg` coverage with `Sweep.sweep_contradiction`. -/
theorem leaf_contradiction {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    {p : LeafParams} (hhead : checkLeafHeader p = true)
    (hbR : cd.b ≤ (p.bR : ℝ) / (Q : ℝ))
    (hcov : IntervalNeg p cd.a cd.b cd.R cd.s_in (-Q) Q) : False := by
  have hh := hhead
  simp only [checkLeafHeader, Bool.and_eq_true, decide_eq_true_eq] at hh
  have hw1 : (0 : ℝ) ≤ (p.w1 : ℝ) := by exact_mod_cast hh.1.1.1.2
  have hw2 : (0 : ℝ) ≤ (p.w2 : ℝ) := by exact_mod_cast hh.1.1.2
  have hw3 : (0 : ℝ) ≤ (p.w3 : ℝ) := by exact_mod_cast hh.1.2
  have hvb : ValidBlocks cd.b (blocksToReal p.blocks) := checkBlocks_sound hbR hh.2
  refine sweep_contradiction hf cd hw1 hw2 hw3 hvb ?_
  intro t ht
  have htI := admissible_roots_mem_Icc hf t ht
  have ht_lo : ((-Q : Int) : ℝ) / (Q : ℝ) ≤ t := by
    push_cast; rw [neg_div, div_self (ne_of_gt Q_pos)]; exact htI.1
  have ht_hi : t ≤ (Q : ℝ) / (Q : ℝ) := by
    rw [div_self (ne_of_gt Q_pos)]; exact htI.2
  exact hcov t ht_lo ht_hi
    (admissible_ne_root_of_escape cd.haE t ht).symm
    (admissible_ne_root_of_escape cd.hbE t ht).symm
    (admissible_ne_root_of_escape cd.hRE t ht).symm

/-- **Stage-1 Leaf Contradiction Theorem** (uses `s = 0` and `blocks = []` with `a + b + R ≤ m1`). -/
theorem stage1_leaf_contradiction {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    {p : LeafParams} (hhead : checkLeafHeader p = true) (hblks : p.blocks = [])
    (hcov : IntervalNeg p cd.a cd.b cd.R 0 (-Q) Q) : False := by
  have hh := hhead
  simp only [checkLeafHeader, Bool.and_eq_true, decide_eq_true_eq] at hh
  have hw1 : (0 : ℝ) ≤ (p.w1 : ℝ) := by exact_mod_cast hh.1.1.1.2
  have hw2 : (0 : ℝ) ≤ (p.w2 : ℝ) := by exact_mod_cast hh.1.1.2
  have hw3 : (0 : ℝ) ≤ (p.w3 : ℝ) := by exact_mod_cast hh.1.2
  have hvb : ValidBlocks cd.b (blocksToReal p.blocks) := by
    rw [hblks]; simp [blocksToReal, ValidBlocks]
  refine sweep_contradiction hf cd hw1 hw2 hw3 hvb ?_
  intro t ht
  have htI := admissible_roots_mem_Icc hf t ht
  have ht_lo : ((-Q : Int) : ℝ) / (Q : ℝ) ≤ t := by
    push_cast; rw [neg_div, div_self (ne_of_gt Q_pos)]; exact htI.1
  have ht_hi : t ≤ (Q : ℝ) / (Q : ℝ) := by
    rw [div_self (ne_of_gt Q_pos)]; exact htI.2
  have h := hcov t ht_lo ht_hi
    (admissible_ne_root_of_escape cd.haE t ht).symm
    (admissible_ne_root_of_escape cd.hbE t ht).symm
    (admissible_ne_root_of_escape cd.hRE t ht).symm
  rw [hblks] at h ⊢
  simpa [blocksToReal, sweepPen] using h

/-! ### Box-Splitting & Tightening Combinators for Stage 1 and Stage 2 Trees -/

lemma split_b {b bL mid bR : ℝ} (hlo : bL ≤ b) (hhi : b ≤ bR)
    (h1 : bL ≤ b → b ≤ mid → False) (h2 : mid ≤ b → b ≤ bR → False) : False := by
  rcases le_total b mid with h | h
  · exact h1 hlo h
  · exact h2 h hhi

lemma split_R {R RL mid RR : ℝ} (hlo : RL ≤ R) (hhi : R ≤ RR)
    (h1 : RL ≤ R → R ≤ mid → False) (h2 : mid ≤ R → R ≤ RR → False) : False := by
  rcases le_total R mid with h | h
  · exact h1 hlo h
  · exact h2 h hhi

lemma split_s {s sL mid sR : ℝ} (hlo : sL ≤ s) (hhi : s ≤ sR)
    (h1 : sL ≤ s → s ≤ mid → False) (h2 : mid ≤ s → s ≤ sR → False) : False := by
  rcases le_total s mid with h | h
  · exact h1 hlo h
  · exact h2 h hhi

lemma tighten_box {a b R s m0 bL bR RL RR sL sR bRe RRe sRe : ℝ}
    (ha : 1 ≤ a) (hsum : a + b + R + s ≤ m0)
    (hbL : bL ≤ b) (hbR : b ≤ bR) (hRL : RL ≤ R) (hRR : R ≤ RR) (hsL : sL ≤ s) (hsR : s ≤ sR)
    (hbRe : bRe = min bR (m0 - 1 - RL - sL))
    (hRRe : RRe = min RR (m0 - 1 - bL - sL))
    (hsRe : sRe = min sR (m0 - 1 - bL - RL)) :
    b ≤ bRe ∧ R ≤ RRe ∧ s ≤ sRe := by
  rw [hbRe, hRRe, hsRe]
  exact ⟨le_min hbR (by linarith), le_min hRR (by linarith), le_min hsR (by linarith)⟩

lemma tighten_box_int {a b R s : ℝ} {m0i bL bR RL RR sL sR bRe RRe sRe : Int}
    (ha : 1 ≤ a) (hsum : a + b + R + s ≤ (m0i : ℝ) / (Q : ℝ))
    (hbL : (bL : ℝ) / (Q : ℝ) ≤ b) (hbR : b ≤ (bR : ℝ) / (Q : ℝ))
    (hRL : (RL : ℝ) / (Q : ℝ) ≤ R) (hRR : R ≤ (RR : ℝ) / (Q : ℝ))
    (hsL : (sL : ℝ) / (Q : ℝ) ≤ s) (hsR : s ≤ (sR : ℝ) / (Q : ℝ))
    (hchk : (decide (bR ≤ bRe ∨ m0i - Q - RL - sL ≤ bRe) &&
             decide (RR ≤ RRe ∨ m0i - Q - bL - sL ≤ RRe) &&
             decide (sR ≤ sRe ∨ m0i - Q - bL - RL ≤ sRe)) = true) :
    b ≤ (bRe : ℝ) / (Q : ℝ) ∧ R ≤ (RRe : ℝ) / (Q : ℝ) ∧ s ≤ (sRe : ℝ) / (Q : ℝ) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hb_c, hR_c⟩, hs_c⟩
  have hQ1 : ((Q : Int) : ℝ) / (Q : ℝ) = 1 := div_self (ne_of_gt Q_pos)
  refine ⟨?_, ?_, ?_⟩
  · rcases hb_c with h | h
    · exact le_trans hbR (div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt Q_pos))
    · have h1 : ((m0i - Q - RL - sL : Int) : ℝ) / (Q : ℝ) ≤ (bRe : ℝ) / (Q : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt Q_pos)
      push_cast at h1; simp only [sub_div] at h1; linarith
  · rcases hR_c with h | h
    · exact le_trans hRR (div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt Q_pos))
    · have h1 : ((m0i - Q - bL - sL : Int) : ℝ) / (Q : ℝ) ≤ (RRe : ℝ) / (Q : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt Q_pos)
      push_cast at h1; simp only [sub_div] at h1; linarith
  · rcases hs_c with h | h
    · exact le_trans hsR (div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt Q_pos))
    · have h1 : ((m0i - Q - bL - RL : Int) : ℝ) / (Q : ℝ) ≤ (sRe : ℝ) / (Q : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt Q_pos)
      push_cast at h1; simp only [sub_div] at h1; linarith

end Erdos1038.CellEval
