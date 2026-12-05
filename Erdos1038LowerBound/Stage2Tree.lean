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
public import Erdos1038LowerBound.Stage2Cert00
public import Erdos1038LowerBound.Stage2Cert01
public import Erdos1038LowerBound.Stage2Cert02
public import Erdos1038LowerBound.Stage2Cert03
public import Erdos1038LowerBound.Stage2Cert04
public import Erdos1038LowerBound.Stage2Cert05
public import Erdos1038LowerBound.Stage2Cert06
public import Erdos1038LowerBound.Stage2Cert07
public import Erdos1038LowerBound.Stage2Cert08
public import Erdos1038LowerBound.Stage2Cert09
public import Erdos1038LowerBound.Stage2Cert10
public import Erdos1038LowerBound.Stage2Cert11
public import Erdos1038LowerBound.Stage2Cert12
public import Erdos1038LowerBound.Stage2Cert13
public import Erdos1038LowerBound.Stage2Cert14
public import Erdos1038LowerBound.Stage2Cert15
public import Erdos1038LowerBound.Stage2Cert16
public import Erdos1038LowerBound.Stage2Cert17
public import Erdos1038LowerBound.Stage2Cert18
public import Erdos1038LowerBound.Stage2Cert19
public import Erdos1038LowerBound.Stage2Cert20
public import Erdos1038LowerBound.Stage2Cert21
public import Erdos1038LowerBound.Stage2Cert22
public import Erdos1038LowerBound.Stage2Cert23

/-!
# Stage 2 Binary Split Tree (`a + b + R + s_in > 229 / 125`)

Assembles all 632 verified Stage-2 leaves (33579 adaptive `t`-cells across
24 parallel pure-kernel `decide` shards) over the canonical parameter box
`[0, 104/125]^2 × [0, 47/1000]` to rule out `a + b + R + s_in ≤ 229 / 125`.
-/

@[expose] public section

open scoped Real
open Polynomial Erdos1038.Canonical Erdos1038.CellEval
open Erdos1038.Stage2Cert00
open Erdos1038.Stage2Cert01
open Erdos1038.Stage2Cert02
open Erdos1038.Stage2Cert03
open Erdos1038.Stage2Cert04
open Erdos1038.Stage2Cert05
open Erdos1038.Stage2Cert06
open Erdos1038.Stage2Cert07
open Erdos1038.Stage2Cert08
open Erdos1038.Stage2Cert09
open Erdos1038.Stage2Cert10
open Erdos1038.Stage2Cert11
open Erdos1038.Stage2Cert12
open Erdos1038.Stage2Cert13
open Erdos1038.Stage2Cert14
open Erdos1038.Stage2Cert15
open Erdos1038.Stage2Cert16
open Erdos1038.Stage2Cert17
open Erdos1038.Stage2Cert18
open Erdos1038.Stage2Cert19
open Erdos1038.Stage2Cert20
open Erdos1038.Stage2Cert21
open Erdos1038.Stage2Cert22
open Erdos1038.Stage2Cert23

namespace Erdos1038.Stage2Tree

private theorem s2_sub_0 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_b (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_0 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s2_leaf_1 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s2_leaf_2 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hsL hsR =>
        s2_leaf_3 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_4 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_5 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hbL hbR =>
    split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_b (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s2_leaf_6 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s2_leaf_7 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hbL hbR =>
          split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
                (fun hRL hRR =>
                s2_leaf_8 hf cd hbL hbR hRL hRR hsL hsR hsum)
                (fun hRL hRR =>
                s2_leaf_9 hf cd hbL hbR hRL hRR hsL hsR hsum))
              (fun hsL hsR =>
              split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
                (fun hRL hRR =>
                s2_leaf_10 hf cd hbL hbR hRL hRR hsL hsR hsum)
                (fun hRL hRR =>
                s2_leaf_11 hf cd hbL hbR hRL hRR hsL hsR hsum)))
            (fun hRL hRR =>
            split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_12 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_13 hf cd hbL hbR hRL hRR hsL hsR hsum))))
        (fun hsL hsR =>
        split_b (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s2_leaf_14 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s2_leaf_15 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hbL hbR =>
          split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            split_s (mid := ((1155072 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_16 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_17 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hRL hRR =>
            s2_leaf_18 hf cd hbL hbR hRL hRR hsL hsR hsum))))
      (fun hRL hRR =>
      split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_b (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_19 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          split_R (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_20 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_21 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hRL hRR =>
            s2_leaf_22 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hsL hsR =>
        split_b (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_b (mid := ((1064960 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            s2_leaf_23 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hbL hbR =>
            s2_leaf_24 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hbL hbR =>
          split_R (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s2_leaf_25 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s2_leaf_26 hf cd hbL hbR hRL hRR hsL hsR hsum)))))

private theorem s2_sub_1 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      s2_leaf_27 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hRL hRR =>
      s2_leaf_28 hf cd hbL hbR hRL hRR hsL hsR hsum))
    (fun hbL hbR =>
    split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_s (mid := ((2310144 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_b (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_29 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s2_leaf_30 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s2_leaf_31 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hsL hsR =>
        s2_leaf_32 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      split_s (mid := ((2310144 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_33 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_34 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_2 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_s (mid := ((1540096 : Int) : ℝ) / (Q : ℝ)) hsL hsR
    (fun hsL hsR =>
    split_b (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((2555904 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_35 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_36 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_37 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_R (mid := ((2555904 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_38 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          split_b (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            s2_leaf_39 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hbL hbR =>
            s2_leaf_40 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hRL hRR =>
        s2_leaf_41 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hsL hsR =>
    split_b (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((2555904 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s2_leaf_42 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s2_leaf_43 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_R (mid := ((2555904 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((2310144 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_44 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_45 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_46 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_3 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2129920 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      split_b (mid := ((1916928 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s2_leaf_47 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          s2_leaf_48 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hbL hbR =>
        split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            s2_leaf_49 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hsL hsR =>
            s2_leaf_50 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hRL hRR =>
          s2_leaf_51 hf cd hbL hbR hRL hRR hsL hsR hsum)))
      (fun hsL hsR =>
      split_b (mid := ((1916928 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        s2_leaf_52 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hbL hbR =>
        split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s2_leaf_53 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          s2_leaf_54 hf cd hbL hbR hRL hRR hsL hsR hsum))))
    (fun hRL hRR =>
    split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      s2_leaf_55 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hsL hsR =>
      split_b (mid := ((1916928 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        s2_leaf_56 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hbL hbR =>
        s2_leaf_57 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_4 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2129920 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_b (mid := ((2342912 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            split_b (mid := ((2236416 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              s2_leaf_58 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hbL hbR =>
              s2_leaf_59 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hsL hsR =>
            s2_leaf_60 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hbL hbR =>
          split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            split_b (mid := ((2449408 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              s2_leaf_61 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hbL hbR =>
              split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
                (fun hRL hRR =>
                s2_leaf_62 hf cd hbL hbR hRL hRR hsL hsR hsum)
                (fun hRL hRR =>
                s2_leaf_63 hf cd hbL hbR hRL hRR hsL hsR hsum)))
            (fun hsL hsR =>
            s2_leaf_64 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hRL hRR =>
        split_b (mid := ((2342912 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            s2_leaf_65 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hsL hsR =>
            s2_leaf_66 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hbL hbR =>
          split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            s2_leaf_67 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hsL hsR =>
            s2_leaf_68 hf cd hbL hbR hRL hRR hsL hsR hsum))))
      (fun hsL hsR =>
      split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_b (mid := ((2342912 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_69 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          split_s (mid := ((577536 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            s2_leaf_70 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hsL hsR =>
            s2_leaf_71 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hRL hRR =>
        split_b (mid := ((2342912 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_72 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          s2_leaf_73 hf cd hbL hbR hRL hRR hsL hsR hsum))))
    (fun hRL hRR =>
    split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      split_R (mid := ((638976 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_b (mid := ((2342912 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_74 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            s2_leaf_75 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hsL hsR =>
            s2_leaf_76 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hRL hRR =>
        s2_leaf_77 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hsL hsR =>
      split_R (mid := ((638976 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_b (mid := ((2342912 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_78 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          s2_leaf_79 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_80 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_5 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((2129920 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_s (mid := ((1155072 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_81 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_82 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      split_s (mid := ((1155072 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_83 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_84 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hbL hbR =>
    split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_s (mid := ((1155072 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s2_leaf_85 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          s2_leaf_86 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hsL hsR =>
        s2_leaf_87 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      split_s (mid := ((1155072 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_88 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_89 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_6 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2555904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
    (fun hsL hsR =>
    split_b (mid := ((2129920 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_90 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_91 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_92 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_R (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_93 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          split_R (mid := ((1064960 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s2_leaf_94 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s2_leaf_95 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hRL hRR =>
        s2_leaf_96 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hsL hsR =>
    split_b (mid := ((2129920 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s2_leaf_97 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s2_leaf_98 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_R (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((1155072 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_99 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_100 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_101 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_7 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_b (mid := ((2768896 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_b (mid := ((2662400 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s2_leaf_102 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s2_leaf_103 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hbL hbR =>
          split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s2_leaf_104 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s2_leaf_105 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hsL hsR =>
        split_b (mid := ((2662400 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_106 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s2_leaf_107 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s2_leaf_108 hf cd hbL hbR hRL hRR hsL hsR hsum))))
      (fun hbL hbR =>
      split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          split_b (mid := ((2875392 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_109 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_110 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              split_b (mid := ((2928640 : Int) : ℝ) / (Q : ℝ)) hbL hbR
                (fun hbL hbR =>
                s2_leaf_111 hf cd hbL hbR hRL hRR hsL hsR hsum)
                (fun hbL hbR =>
                s2_leaf_112 hf cd hbL hbR hRL hRR hsL hsR hsum))
              (fun hsL hsR =>
              s2_leaf_113 hf cd hbL hbR hRL hRR hsL hsR hsum)))
          (fun hRL hRR =>
          split_b (mid := ((2875392 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            s2_leaf_114 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hbL hbR =>
            split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_115 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_116 hf cd hbL hbR hRL hRR hsL hsR hsum))))
        (fun hsL hsR =>
        split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          split_b (mid := ((2875392 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            s2_leaf_117 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hbL hbR =>
            s2_leaf_118 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hRL hRR =>
          s2_leaf_119 hf cd hbL hbR hRL hRR hsL hsR hsum))))
    (fun hRL hRR =>
    split_b (mid := ((2768896 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_120 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_121 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_b (mid := ((2875392 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_122 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          s2_leaf_123 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hsL hsR =>
        split_R (mid := ((319488 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s2_leaf_124 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          s2_leaf_125 hf cd hbL hbR hRL hRR hsL hsR hsum))))

private theorem s2_sub_8 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((2981888 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_b (mid := ((2768896 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_s (mid := ((577536 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_s (mid := ((481280 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_126 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_127 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hsL hsR =>
        s2_leaf_128 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_s (mid := ((577536 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s2_leaf_129 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          s2_leaf_130 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hsL hsR =>
        s2_leaf_131 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hRL hRR =>
    split_b (mid := ((2768896 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_s (mid := ((577536 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_132 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_133 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_s (mid := ((577536 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_134 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_135 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_9 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3088384 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      split_b (mid := ((3035136 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_b (mid := ((3008512 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_136 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          split_b (mid := ((3021824 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_137 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_138 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_139 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_140 hf cd hbL hbR hRL hRR hsL hsR hsum))))
        (fun hbL hbR =>
        split_b (mid := ((3061760 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_b (mid := ((3048448 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_141 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_142 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_143 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_144 hf cd hbL hbR hRL hRR hsL hsR hsum)))
          (fun hbL hbR =>
          split_b (mid := ((3075072 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_145 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_146 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_147 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_148 hf cd hbL hbR hRL hRR hsL hsR hsum)))))
      (fun hsL hsR =>
      s2_leaf_149 hf cd hbL hbR hRL hRR hsL hsR hsum))
    (fun hRL hRR =>
    split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      s2_leaf_150 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hsL hsR =>
      s2_leaf_151 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s2_sub_10 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3088384 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3194880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      split_b (mid := ((3141632 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_b (mid := ((3115008 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_b (mid := ((3101696 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_152 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_153 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_154 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_155 hf cd hbL hbR hRL hRR hsL hsR hsum)))
          (fun hbL hbR =>
          split_b (mid := ((3128320 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_156 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_157 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_158 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_159 hf cd hbL hbR hRL hRR hsL hsR hsum))))
        (fun hbL hbR =>
        split_b (mid := ((3168256 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_b (mid := ((3154944 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_160 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_161 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_162 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_163 hf cd hbL hbR hRL hRR hsL hsR hsum)))
          (fun hbL hbR =>
          split_b (mid := ((3181568 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_164 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_165 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_166 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_167 hf cd hbL hbR hRL hRR hsL hsR hsum)))))
      (fun hsL hsR =>
      s2_leaf_168 hf cd hbL hbR hRL hRR hsL hsR hsum))
    (fun hRL hRR =>
    split_b (mid := ((3141632 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_b (mid := ((3115008 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_169 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_170 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hbL hbR =>
        split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_171 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_172 hf cd hbL hbR hRL hRR hsL hsR hsum)))
      (fun hbL hbR =>
      split_b (mid := ((3168256 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_173 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_174 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hbL hbR =>
        s2_leaf_175 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_11 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3194880 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((3088384 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      s2_leaf_176 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hRL hRR =>
      s2_leaf_177 hf cd hbL hbR hRL hRR hsL hsR hsum))
    (fun hbL hbR =>
    split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      s2_leaf_178 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hRL hRR =>
      s2_leaf_179 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s2_sub_12 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((106496 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((3301376 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      split_b (mid := ((3248128 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_180 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_181 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hbL hbR =>
        split_b (mid := ((3274752 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_b (mid := ((3261440 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_182 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_183 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_184 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_185 hf cd hbL hbR hRL hRR hsL hsR hsum)))
          (fun hbL hbR =>
          split_b (mid := ((3288064 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_186 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_187 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_188 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_189 hf cd hbL hbR hRL hRR hsL hsR hsum)))))
      (fun hsL hsR =>
      s2_leaf_190 hf cd hbL hbR hRL hRR hsL hsR hsum))
    (fun hbL hbR =>
    split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      split_b (mid := ((3354624 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_b (mid := ((3328000 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_b (mid := ((3314688 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_191 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_192 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_193 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_194 hf cd hbL hbR hRL hRR hsL hsR hsum)))
          (fun hbL hbR =>
          split_b (mid := ((3341312 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_195 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_196 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_197 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_198 hf cd hbL hbR hRL hRR hsL hsR hsum))))
        (fun hbL hbR =>
        split_b (mid := ((3381248 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_b (mid := ((3367936 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_199 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_200 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_201 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_202 hf cd hbL hbR hRL hRR hsL hsR hsum)))
          (fun hbL hbR =>
          split_b (mid := ((3394560 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_203 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_204 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_205 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_206 hf cd hbL hbR hRL hRR hsL hsR hsum)))))
      (fun hsL hsR =>
      s2_leaf_207 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s2_sub_13 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((106496 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((192512 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((3301376 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_b (mid := ((3248128 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_b (mid := ((3221504 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        s2_leaf_208 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hbL hbR =>
        s2_leaf_209 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_b (mid := ((3274752 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        s2_leaf_210 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hbL hbR =>
        s2_leaf_211 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hbL hbR =>
    split_b (mid := ((3354624 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      s2_leaf_212 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hbL hbR =>
      s2_leaf_213 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s2_sub_14 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3194880 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((212992 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((192512 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    s2_leaf_214 hf cd hbL hbR hRL hRR hsL hsR hsum)
    (fun hRL hRR =>
    s2_leaf_215 hf cd hbL hbR hRL hRR hsL hsR hsum)

private theorem s2_sub_15 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((212992 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((3194880 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      split_b (mid := ((3088384 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        s2_leaf_216 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hbL hbR =>
        s2_leaf_217 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hsL hsR =>
      split_b (mid := ((3088384 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        s2_leaf_218 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hbL hbR =>
        s2_leaf_219 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hbL hbR =>
    split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      s2_leaf_220 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hsL hsR =>
      s2_leaf_221 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s2_sub_16 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2981888 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_b (mid := ((3194880 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_s (mid := ((577536 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_b (mid := ((3088384 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_s (mid := ((481280 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            s2_leaf_222 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hsL hsR =>
            s2_leaf_223 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hbL hbR =>
          s2_leaf_224 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hsL hsR =>
        s2_leaf_225 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_s (mid := ((577536 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_s (mid := ((481280 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_226 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_227 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hsL hsR =>
        s2_leaf_228 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hRL hRR =>
    split_b (mid := ((3194880 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_s (mid := ((577536 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_229 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_230 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_s (mid := ((577536 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_231 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_232 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_17 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((2981888 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      split_R (mid := ((638976 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_b (mid := ((2768896 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            s2_leaf_233 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hsL hsR =>
            s2_leaf_234 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hbL hbR =>
          split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            s2_leaf_235 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hsL hsR =>
            s2_leaf_236 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hRL hRR =>
        s2_leaf_237 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hsL hsR =>
      split_R (mid := ((638976 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_b (mid := ((2768896 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_238 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          s2_leaf_239 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        split_b (mid := ((2768896 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_240 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          s2_leaf_241 hf cd hbL hbR hRL hRR hsL hsR hsum))))
    (fun hbL hbR =>
    split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      split_R (mid := ((638976 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_b (mid := ((3194880 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            s2_leaf_242 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hsL hsR =>
            s2_leaf_243 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hbL hbR =>
          split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            s2_leaf_244 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hsL hsR =>
            s2_leaf_245 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hRL hRR =>
        s2_leaf_246 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hsL hsR =>
      split_R (mid := ((638976 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_b (mid := ((3194880 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_247 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          s2_leaf_248 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_249 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_18 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_b (mid := ((2981888 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_s (mid := ((1155072 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          split_b (mid := ((2768896 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            s2_leaf_250 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hbL hbR =>
            s2_leaf_251 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hRL hRR =>
          s2_leaf_252 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hsL hsR =>
        s2_leaf_253 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_s (mid := ((1155072 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          split_b (mid := ((3194880 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            s2_leaf_254 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hbL hbR =>
            s2_leaf_255 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hRL hRR =>
          s2_leaf_256 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hsL hsR =>
        s2_leaf_257 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hRL hRR =>
    split_b (mid := ((2981888 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_s (mid := ((1155072 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_R (mid := ((638976 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s2_leaf_258 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          s2_leaf_259 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hsL hsR =>
        s2_leaf_260 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_s (mid := ((1155072 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_261 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_262 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_19 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((2555904 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
    (fun hsL hsR =>
    split_R (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_b (mid := ((2981888 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_263 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          split_R (mid := ((1064960 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s2_leaf_264 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s2_leaf_265 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hbL hbR =>
        split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_266 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_267 hf cd hbL hbR hRL hRR hsL hsR hsum)))
      (fun hRL hRR =>
      split_b (mid := ((2981888 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        s2_leaf_268 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hbL hbR =>
        s2_leaf_269 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hsL hsR =>
    split_R (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_b (mid := ((2981888 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_s (mid := ((1155072 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_270 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_271 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hbL hbR =>
        s2_leaf_272 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      split_b (mid := ((2981888 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        s2_leaf_273 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hbL hbR =>
        s2_leaf_274 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_20 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((2555904 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_s (mid := ((2310144 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_b (mid := ((2129920 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s2_leaf_275 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s2_leaf_276 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hbL hbR =>
          split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s2_leaf_277 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s2_leaf_278 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hsL hsR =>
        split_b (mid := ((2129920 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_279 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          s2_leaf_280 hf cd hbL hbR hRL hRR hsL hsR hsum)))
      (fun hRL hRR =>
      split_s (mid := ((2310144 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_b (mid := ((2129920 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_281 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          s2_leaf_282 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hsL hsR =>
        s2_leaf_283 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hbL hbR =>
    split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_s (mid := ((2310144 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          split_b (mid := ((2981888 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((1925120 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_284 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_285 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            s2_leaf_286 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hRL hRR =>
          s2_leaf_287 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hsL hsR =>
        s2_leaf_288 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      split_s (mid := ((2310144 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_b (mid := ((2981888 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_289 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          s2_leaf_290 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hsL hsR =>
        s2_leaf_291 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_21 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_s (mid := ((1540096 : Int) : ℝ) / (Q : ℝ)) hsL hsR
    (fun hsL hsR =>
    split_b (mid := ((2555904 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((2555904 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_292 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          split_b (mid := ((2129920 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            s2_leaf_293 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hbL hbR =>
            s2_leaf_294 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hRL hRR =>
        split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_295 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_296 hf cd hbL hbR hRL hRR hsL hsR hsum)))
      (fun hbL hbR =>
      split_R (mid := ((2555904 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_297 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          split_b (mid := ((2981888 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            s2_leaf_298 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hbL hbR =>
            s2_leaf_299 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hRL hRR =>
        s2_leaf_300 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hsL hsR =>
    split_b (mid := ((2555904 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((2555904 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((2310144 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_301 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_302 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_303 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_R (mid := ((2555904 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_b (mid := ((2981888 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_304 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          s2_leaf_305 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_306 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_22 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((1703936 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_R (mid := ((1703936 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_s (mid := ((4620288 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_b (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_307 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s2_leaf_308 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s2_leaf_309 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hsL hsR =>
        s2_leaf_310 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      split_s (mid := ((4620288 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_b (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_311 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          s2_leaf_312 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hsL hsR =>
        s2_leaf_313 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hbL hbR =>
    split_R (mid := ((1703936 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_s (mid := ((4620288 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_b (mid := ((2555904 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s2_leaf_314 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s2_leaf_315 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hbL hbR =>
          split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s2_leaf_316 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s2_leaf_317 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hsL hsR =>
        s2_leaf_318 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      split_s (mid := ((4620288 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_319 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_320 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_23 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_s (mid := ((3080192 : Int) : ℝ) / (Q : ℝ)) hsL hsR
    (fun hsL hsR =>
    split_b (mid := ((1703936 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((5111808 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((1540096 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_321 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          split_R (mid := ((4259840 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            split_b (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              s2_leaf_322 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hbL hbR =>
              s2_leaf_323 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hRL hRR =>
            s2_leaf_324 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hRL hRR =>
        split_s (mid := ((1540096 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_325 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_326 hf cd hbL hbR hRL hRR hsL hsR hsum)))
      (fun hbL hbR =>
      split_R (mid := ((5111808 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((1540096 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_327 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_328 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_329 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hsL hsR =>
    split_b (mid := ((1703936 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((5111808 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((4620288 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_330 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_331 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_332 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_R (mid := ((5111808 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s2_leaf_333 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s2_leaf_334 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_24 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3620864 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      split_b (mid := ((3514368 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            split_b (mid := ((3461120 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              split_b (mid := ((3434496 : Int) : ℝ) / (Q : ℝ)) hbL hbR
                (fun hbL hbR =>
                split_b (mid := ((3421184 : Int) : ℝ) / (Q : ℝ)) hbL hbR
                  (fun hbL hbR =>
                  split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                    (fun hsL hsR =>
                    s2_leaf_335 hf cd hbL hbR hRL hRR hsL hsR hsum)
                    (fun hsL hsR =>
                    s2_leaf_336 hf cd hbL hbR hRL hRR hsL hsR hsum))
                  (fun hbL hbR =>
                  split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                    (fun hsL hsR =>
                    s2_leaf_337 hf cd hbL hbR hRL hRR hsL hsR hsum)
                    (fun hsL hsR =>
                    s2_leaf_338 hf cd hbL hbR hRL hRR hsL hsR hsum)))
                (fun hbL hbR =>
                split_b (mid := ((3447808 : Int) : ℝ) / (Q : ℝ)) hbL hbR
                  (fun hbL hbR =>
                  split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                    (fun hsL hsR =>
                    s2_leaf_339 hf cd hbL hbR hRL hRR hsL hsR hsum)
                    (fun hsL hsR =>
                    s2_leaf_340 hf cd hbL hbR hRL hRR hsL hsR hsum))
                  (fun hbL hbR =>
                  split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                    (fun hsL hsR =>
                    s2_leaf_341 hf cd hbL hbR hRL hRR hsL hsR hsum)
                    (fun hsL hsR =>
                    s2_leaf_342 hf cd hbL hbR hRL hRR hsL hsR hsum))))
              (fun hbL hbR =>
              split_b (mid := ((3487744 : Int) : ℝ) / (Q : ℝ)) hbL hbR
                (fun hbL hbR =>
                split_b (mid := ((3474432 : Int) : ℝ) / (Q : ℝ)) hbL hbR
                  (fun hbL hbR =>
                  split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                    (fun hsL hsR =>
                    s2_leaf_343 hf cd hbL hbR hRL hRR hsL hsR hsum)
                    (fun hsL hsR =>
                    s2_leaf_344 hf cd hbL hbR hRL hRR hsL hsR hsum))
                  (fun hbL hbR =>
                  split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                    (fun hsL hsR =>
                    s2_leaf_345 hf cd hbL hbR hRL hRR hsL hsR hsum)
                    (fun hsL hsR =>
                    s2_leaf_346 hf cd hbL hbR hRL hRR hsL hsR hsum)))
                (fun hbL hbR =>
                split_b (mid := ((3501056 : Int) : ℝ) / (Q : ℝ)) hbL hbR
                  (fun hbL hbR =>
                  split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                    (fun hsL hsR =>
                    s2_leaf_347 hf cd hbL hbR hRL hRR hsL hsR hsum)
                    (fun hsL hsR =>
                    s2_leaf_348 hf cd hbL hbR hRL hRR hsL hsR hsum))
                  (fun hbL hbR =>
                  split_s (mid := ((48128 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                    (fun hsL hsR =>
                    s2_leaf_349 hf cd hbL hbR hRL hRR hsL hsR hsum)
                    (fun hsL hsR =>
                    s2_leaf_350 hf cd hbL hbR hRL hRR hsL hsR hsum)))))
            (fun hsL hsR =>
            s2_leaf_351 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hRL hRR =>
          s2_leaf_352 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hbL hbR =>
        split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          split_b (mid := ((3567616 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_b (mid := ((3540992 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              s2_leaf_353 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hbL hbR =>
              s2_leaf_354 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            s2_leaf_355 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hRL hRR =>
          s2_leaf_356 hf cd hbL hbR hRL hRR hsL hsR hsum)))
      (fun hsL hsR =>
      split_b (mid := ((3514368 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s2_leaf_357 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          s2_leaf_358 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hbL hbR =>
        split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s2_leaf_359 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          s2_leaf_360 hf cd hbL hbR hRL hRR hsL hsR hsum))))
    (fun hRL hRR =>
    split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      s2_leaf_361 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hsL hsR =>
      s2_leaf_362 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s2_sub_25 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3620864 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      split_b (mid := ((3727360 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          split_b (mid := ((3674112 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            s2_leaf_363 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hbL hbR =>
            s2_leaf_364 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hRL hRR =>
          s2_leaf_365 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hbL hbR =>
        split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s2_leaf_366 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          s2_leaf_367 hf cd hbL hbR hRL hRR hsL hsR hsum)))
      (fun hsL hsR =>
      split_b (mid := ((3727360 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        s2_leaf_368 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hbL hbR =>
        s2_leaf_369 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hRL hRR =>
    split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      s2_leaf_370 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hsL hsR =>
      s2_leaf_371 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s2_sub_26 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((3620864 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_s (mid := ((577536 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_372 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_373 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      s2_leaf_374 hf cd hbL hbR hRL hRR hsL hsR hsum))
    (fun hbL hbR =>
    split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_s (mid := ((577536 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_375 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_376 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      s2_leaf_377 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s2_sub_27 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((3833856 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
    (fun hsL hsR =>
    split_b (mid := ((3620864 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((638976 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_378 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_379 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_380 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_R (mid := ((638976 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_381 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_382 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_383 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hsL hsR =>
    split_b (mid := ((3620864 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((638976 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s2_leaf_384 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s2_leaf_385 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_R (mid := ((638976 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s2_leaf_386 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s2_leaf_387 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_28 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3833856 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_b (mid := ((4046848 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
              (fun hRL hRR =>
              split_b (mid := ((3940352 : Int) : ℝ) / (Q : ℝ)) hbL hbR
                (fun hbL hbR =>
                s2_leaf_388 hf cd hbL hbR hRL hRR hsL hsR hsum)
                (fun hbL hbR =>
                s2_leaf_389 hf cd hbL hbR hRL hRR hsL hsR hsum))
              (fun hRL hRR =>
              s2_leaf_390 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hsL hsR =>
            s2_leaf_391 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hbL hbR =>
          split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            split_b (mid := ((4153344 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR
                (fun hRL hRR =>
                s2_leaf_392 hf cd hbL hbR hRL hRR hsL hsR hsum)
                (fun hRL hRR =>
                s2_leaf_393 hf cd hbL hbR hRL hRR hsL hsR hsum))
              (fun hbL hbR =>
              split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                (fun hsL hsR =>
                s2_leaf_394 hf cd hbL hbR hRL hRR hsL hsR hsum)
                (fun hsL hsR =>
                s2_leaf_395 hf cd hbL hbR hRL hRR hsL hsR hsum)))
            (fun hsL hsR =>
            s2_leaf_396 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hRL hRR =>
        split_b (mid := ((4046848 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            s2_leaf_397 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hsL hsR =>
            s2_leaf_398 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hbL hbR =>
          split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            s2_leaf_399 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hsL hsR =>
            s2_leaf_400 hf cd hbL hbR hRL hRR hsL hsR hsum))))
      (fun hsL hsR =>
      split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_b (mid := ((4046848 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_s (mid := ((577536 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            s2_leaf_401 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hsL hsR =>
            s2_leaf_402 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hbL hbR =>
          s2_leaf_403 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_404 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hRL hRR =>
    split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      split_R (mid := ((638976 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_b (mid := ((4046848 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_405 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          s2_leaf_406 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_407 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hsL hsR =>
      split_R (mid := ((638976 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s2_leaf_408 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s2_leaf_409 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_29 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((3833856 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_s (mid := ((1155072 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_b (mid := ((3620864 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s2_leaf_410 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s2_leaf_411 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hbL hbR =>
          s2_leaf_412 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hsL hsR =>
        s2_leaf_413 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      split_s (mid := ((1155072 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_414 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_415 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hbL hbR =>
    split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_s (mid := ((1155072 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_416 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_417 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      s2_leaf_418 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s2_sub_30 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4259840 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
    (fun hsL hsR =>
    split_b (mid := ((3833856 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_419 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_420 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_421 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_R (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_422 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_423 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_424 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hsL hsR =>
    split_b (mid := ((3833856 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s2_leaf_425 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s2_leaf_426 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_R (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s2_leaf_427 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s2_leaf_428 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_31 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4685824 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
    (fun hsL hsR =>
    split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_b (mid := ((4472832 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            split_b (mid := ((4366336 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              s2_leaf_429 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hbL hbR =>
              s2_leaf_430 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hsL hsR =>
            s2_leaf_431 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hsL hsR =>
          s2_leaf_432 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hbL hbR =>
        split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          split_b (mid := ((4579328 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_b (mid := ((4526080 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              s2_leaf_433 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hbL hbR =>
              split_b (mid := ((4552704 : Int) : ℝ) / (Q : ℝ)) hbL hbR
                (fun hbL hbR =>
                s2_leaf_434 hf cd hbL hbR hRL hRR hsL hsR hsum)
                (fun hbL hbR =>
                s2_leaf_435 hf cd hbL hbR hRL hRR hsL hsR hsum)))
            (fun hbL hbR =>
            split_b (mid := ((4632576 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              split_b (mid := ((4605952 : Int) : ℝ) / (Q : ℝ)) hbL hbR
                (fun hbL hbR =>
                split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                  (fun hsL hsR =>
                  s2_leaf_436 hf cd hbL hbR hRL hRR hsL hsR hsum)
                  (fun hsL hsR =>
                  s2_leaf_437 hf cd hbL hbR hRL hRR hsL hsR hsum))
                (fun hbL hbR =>
                split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                  (fun hsL hsR =>
                  s2_leaf_438 hf cd hbL hbR hRL hRR hsL hsR hsum)
                  (fun hsL hsR =>
                  s2_leaf_439 hf cd hbL hbR hRL hRR hsL hsR hsum)))
              (fun hbL hbR =>
              split_b (mid := ((4659200 : Int) : ℝ) / (Q : ℝ)) hbL hbR
                (fun hbL hbR =>
                split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                  (fun hsL hsR =>
                  s2_leaf_440 hf cd hbL hbR hRL hRR hsL hsR hsum)
                  (fun hsL hsR =>
                  s2_leaf_441 hf cd hbL hbR hRL hRR hsL hsR hsum))
                (fun hbL hbR =>
                split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                  (fun hsL hsR =>
                  s2_leaf_442 hf cd hbL hbR hRL hRR hsL hsR hsum)
                  (fun hsL hsR =>
                  s2_leaf_443 hf cd hbL hbR hRL hRR hsL hsR hsum)))))
          (fun hsL hsR =>
          s2_leaf_444 hf cd hbL hbR hRL hRR hsL hsR hsum)))
      (fun hRL hRR =>
      split_b (mid := ((4472832 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_445 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_446 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hbL hbR =>
        split_b (mid := ((4579328 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          s2_leaf_447 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hbL hbR =>
          s2_leaf_448 hf cd hbL hbR hRL hRR hsL hsR hsum))))
    (fun hsL hsR =>
    split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_s (mid := ((577536 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_449 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_450 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      s2_leaf_451 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s2_sub_32 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4685824 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((4898816 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      split_b (mid := ((4792320 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_b (mid := ((4739072 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_b (mid := ((4712448 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_452 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_453 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_454 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_455 hf cd hbL hbR hRL hRR hsL hsR hsum)))
          (fun hbL hbR =>
          split_b (mid := ((4765696 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_456 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_457 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_458 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_459 hf cd hbL hbR hRL hRR hsL hsR hsum))))
        (fun hbL hbR =>
        split_b (mid := ((4845568 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_b (mid := ((4818944 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_460 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_461 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_462 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_463 hf cd hbL hbR hRL hRR hsL hsR hsum)))
          (fun hbL hbR =>
          split_b (mid := ((4872192 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_464 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_465 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_466 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_467 hf cd hbL hbR hRL hRR hsL hsR hsum)))))
      (fun hsL hsR =>
      s2_leaf_468 hf cd hbL hbR hRL hRR hsL hsR hsum))
    (fun hRL hRR =>
    split_b (mid := ((4792320 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      s2_leaf_469 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hbL hbR =>
      s2_leaf_470 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s2_sub_33 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4898816 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((385024 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_b (mid := ((5005312 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_b (mid := ((4952064 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          split_b (mid := ((4925440 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_471 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_472 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_473 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_474 hf cd hbL hbR hRL hRR hsL hsR hsum)))
          (fun hsL hsR =>
          s2_leaf_475 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hbL hbR =>
        split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          split_b (mid := ((4978688 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_476 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_477 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            split_s (mid := ((96256 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_478 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_479 hf cd hbL hbR hRL hRR hsL hsR hsum)))
          (fun hsL hsR =>
          s2_leaf_480 hf cd hbL hbR hRL hRR hsL hsR hsum)))
      (fun hbL hbR =>
      s2_leaf_481 hf cd hbL hbR hRL hRR hsL hsR hsum))
    (fun hRL hRR =>
    s2_leaf_482 hf cd hbL hbR hRL hRR hsL hsR hsum)

private theorem s2_sub_34 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4685824 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((425984 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((385024 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((4898816 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    s2_leaf_483 hf cd hbL hbR hRL hRR hsL hsR hsum)
    (fun hbL hbR =>
    s2_leaf_484 hf cd hbL hbR hRL hRR hsL hsR hsum)

private theorem s2_sub_35 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((425984 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((770048 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((4685824 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      split_b (mid := ((4472832 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        s2_leaf_485 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hbL hbR =>
        s2_leaf_486 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hsL hsR =>
      s2_leaf_487 hf cd hbL hbR hRL hRR hsL hsR hsum))
    (fun hbL hbR =>
    split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      s2_leaf_488 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hsL hsR =>
      s2_leaf_489 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s2_sub_36 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((851968 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((770048 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_b (mid := ((4685824 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_s (mid := ((1155072 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_490 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_491 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      s2_leaf_492 hf cd hbL hbR hRL hRR hsL hsR hsum))
    (fun hRL hRR =>
    s2_leaf_493 hf cd hbL hbR hRL hRR hsL hsR hsum)

private theorem s2_sub_37 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((4259840 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((851968 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((1540096 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
    (fun hsL hsR =>
    split_R (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_b (mid := ((4685824 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_494 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_495 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hbL hbR =>
        s2_leaf_496 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      s2_leaf_497 hf cd hbL hbR hRL hRR hsL hsR hsum))
    (fun hsL hsR =>
    split_R (mid := ((1277952 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      s2_leaf_498 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hRL hRR =>
      s2_leaf_499 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s2_sub_38 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((1703936 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((1540096 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((4259840 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_s (mid := ((2310144 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_b (mid := ((3833856 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s2_leaf_500 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s2_leaf_501 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hbL hbR =>
          split_b (mid := ((4046848 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            s2_leaf_502 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hbL hbR =>
            s2_leaf_503 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hsL hsR =>
        s2_leaf_504 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      split_s (mid := ((2310144 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_505 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_506 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hbL hbR =>
    split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_s (mid := ((2310144 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_507 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_508 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      s2_leaf_509 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s2_sub_39 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((5111808 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((1703936 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_s (mid := ((1540096 : Int) : ℝ) / (Q : ℝ)) hsL hsR
    (fun hsL hsR =>
    split_b (mid := ((4259840 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((2555904 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_510 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_511 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_512 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_R (mid := ((2555904 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_513 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_514 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_515 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hsL hsR =>
    split_b (mid := ((4259840 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((2555904 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s2_leaf_516 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s2_leaf_517 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_R (mid := ((2555904 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s2_leaf_518 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s2_leaf_519 hf cd hbL hbR hRL hRR hsL hsR hsum)))

private theorem s2_sub_40 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((5111808 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((3080192 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((1703936 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_s (mid := ((1540096 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_b (mid := ((5963776 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
              (fun hRL hRR =>
              split_b (mid := ((5537792 : Int) : ℝ) / (Q : ℝ)) hbL hbR
                (fun hbL hbR =>
                split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                  (fun hsL hsR =>
                  split_b (mid := ((5324800 : Int) : ℝ) / (Q : ℝ)) hbL hbR
                    (fun hbL hbR =>
                    split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
                      (fun hRL hRR =>
                      s2_leaf_520 hf cd hbL hbR hRL hRR hsL hsR hsum)
                      (fun hRL hRR =>
                      s2_leaf_521 hf cd hbL hbR hRL hRR hsL hsR hsum))
                    (fun hbL hbR =>
                    split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR
                      (fun hRL hRR =>
                      s2_leaf_522 hf cd hbL hbR hRL hRR hsL hsR hsum)
                      (fun hRL hRR =>
                      s2_leaf_523 hf cd hbL hbR hRL hRR hsL hsR hsum)))
                  (fun hsL hsR =>
                  s2_leaf_524 hf cd hbL hbR hRL hRR hsL hsR hsum))
                (fun hbL hbR =>
                split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                  (fun hsL hsR =>
                  s2_leaf_525 hf cd hbL hbR hRL hRR hsL hsR hsum)
                  (fun hsL hsR =>
                  s2_leaf_526 hf cd hbL hbR hRL hRR hsL hsR hsum)))
              (fun hRL hRR =>
              split_b (mid := ((5537792 : Int) : ℝ) / (Q : ℝ)) hbL hbR
                (fun hbL hbR =>
                split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                  (fun hsL hsR =>
                  s2_leaf_527 hf cd hbL hbR hRL hRR hsL hsR hsum)
                  (fun hsL hsR =>
                  s2_leaf_528 hf cd hbL hbR hRL hRR hsL hsR hsum))
                (fun hbL hbR =>
                s2_leaf_529 hf cd hbL hbR hRL hRR hsL hsR hsum)))
            (fun hsL hsR =>
            split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
              (fun hRL hRR =>
              s2_leaf_530 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hRL hRR =>
              s2_leaf_531 hf cd hbL hbR hRL hRR hsL hsR hsum)))
          (fun hbL hbR =>
          split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR
              (fun hRL hRR =>
              s2_leaf_532 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hRL hRR =>
              s2_leaf_533 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hsL hsR =>
            s2_leaf_534 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hRL hRR =>
        split_b (mid := ((5963776 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            s2_leaf_535 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hsL hsR =>
            s2_leaf_536 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hbL hbR =>
          split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
            (fun hsL hsR =>
            s2_leaf_537 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hsL hsR =>
            s2_leaf_538 hf cd hbL hbR hRL hRR hsL hsR hsum))))
      (fun hsL hsR =>
      split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s2_leaf_539 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s2_leaf_540 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hRL hRR =>
    split_s (mid := ((1540096 : Int) : ℝ) / (Q : ℝ)) hsL hsR
      (fun hsL hsR =>
      s2_leaf_541 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hsL hsR =>
      s2_leaf_542 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s2_sub_41 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((3407872 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((3080192 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((5111808 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_R (mid := ((1703936 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_s (mid := ((4620288 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        split_b (mid := ((4259840 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_b (mid := ((3833856 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_b (mid := ((3620864 : Int) : ℝ) / (Q : ℝ)) hbL hbR
              (fun hbL hbR =>
              split_s (mid := ((3850240 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                (fun hsL hsR =>
                s2_leaf_543 hf cd hbL hbR hRL hRR hsL hsR hsum)
                (fun hsL hsR =>
                s2_leaf_544 hf cd hbL hbR hRL hRR hsL hsR hsum))
              (fun hbL hbR =>
              s2_leaf_545 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            s2_leaf_546 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hbL hbR =>
          s2_leaf_547 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hsL hsR =>
        s2_leaf_548 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      s2_leaf_549 hf cd hbL hbR hRL hRR hsL hsR hsum))
    (fun hbL hbR =>
    split_R (mid := ((1703936 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      s2_leaf_550 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hRL hRR =>
      s2_leaf_551 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s2_sub_42 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((3407872 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_s (mid := ((3080192 : Int) : ℝ) / (Q : ℝ)) hsL hsR
    (fun hsL hsR =>
    split_b (mid := ((5111808 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((5111808 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((1540096 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_552 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_553 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_554 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_R (mid := ((5111808 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((1540096 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_555 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_556 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_557 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hsL hsR =>
    split_b (mid := ((5111808 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((5111808 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s2_leaf_558 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s2_leaf_559 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      s2_leaf_560 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s2_sub_43 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((6815744 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((3407872 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_R (mid := ((10223616 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_s (mid := ((3080192 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_561 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        split_R (mid := ((8519680 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s2_leaf_562 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          s2_leaf_563 hf cd hbL hbR hRL hRR hsL hsR hsum)))
      (fun hRL hRR =>
      split_s (mid := ((3080192 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_564 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_565 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hbL hbR =>
    split_R (mid := ((10223616 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_s (mid := ((3080192 : Int) : ℝ) / (Q : ℝ)) hsL hsR
        (fun hsL hsR =>
        s2_leaf_566 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hsL hsR =>
        s2_leaf_567 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hRL hRR =>
      s2_leaf_568 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s2_sub_44 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((6815744 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((6815744 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_b (mid := ((10223616 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((3407872 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((3080192 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          split_b (mid := ((8519680 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_R (mid := ((1703936 : Int) : ℝ) / (Q : ℝ)) hRL hRR
              (fun hRL hRR =>
              split_s (mid := ((1540096 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                (fun hsL hsR =>
                split_b (mid := ((7667712 : Int) : ℝ) / (Q : ℝ)) hbL hbR
                  (fun hbL hbR =>
                  split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR
                    (fun hRL hRR =>
                    split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                      (fun hsL hsR =>
                      s2_leaf_569 hf cd hbL hbR hRL hRR hsL hsR hsum)
                      (fun hsL hsR =>
                      s2_leaf_570 hf cd hbL hbR hRL hRR hsL hsR hsum))
                    (fun hRL hRR =>
                    s2_leaf_571 hf cd hbL hbR hRL hRR hsL hsR hsum))
                  (fun hbL hbR =>
                  split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR
                    (fun hRL hRR =>
                    s2_leaf_572 hf cd hbL hbR hRL hRR hsL hsR hsum)
                    (fun hRL hRR =>
                    s2_leaf_573 hf cd hbL hbR hRL hRR hsL hsR hsum)))
                (fun hsL hsR =>
                s2_leaf_574 hf cd hbL hbR hRL hRR hsL hsR hsum))
              (fun hRL hRR =>
              split_s (mid := ((1540096 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                (fun hsL hsR =>
                s2_leaf_575 hf cd hbL hbR hRL hRR hsL hsR hsum)
                (fun hsL hsR =>
                s2_leaf_576 hf cd hbL hbR hRL hRR hsL hsR hsum)))
            (fun hbL hbR =>
            split_R (mid := ((1703936 : Int) : ℝ) / (Q : ℝ)) hRL hRR
              (fun hRL hRR =>
              split_s (mid := ((1540096 : Int) : ℝ) / (Q : ℝ)) hsL hsR
                (fun hsL hsR =>
                split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR
                  (fun hRL hRR =>
                  s2_leaf_577 hf cd hbL hbR hRL hRR hsL hsR hsum)
                  (fun hRL hRR =>
                  s2_leaf_578 hf cd hbL hbR hRL hRR hsL hsR hsum))
                (fun hsL hsR =>
                s2_leaf_579 hf cd hbL hbR hRL hRR hsL hsR hsum))
              (fun hRL hRR =>
              s2_leaf_580 hf cd hbL hbR hRL hRR hsL hsR hsum)))
          (fun hsL hsR =>
          split_b (mid := ((8519680 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            split_R (mid := ((1703936 : Int) : ℝ) / (Q : ℝ)) hRL hRR
              (fun hRL hRR =>
              s2_leaf_581 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hRL hRR =>
              s2_leaf_582 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hbL hbR =>
            s2_leaf_583 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hRL hRR =>
        split_s (mid := ((3080192 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_584 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_585 hf cd hbL hbR hRL hRR hsL hsR hsum)))
      (fun hbL hbR =>
      split_R (mid := ((3407872 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((3080192 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          split_R (mid := ((1703936 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s2_leaf_586 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s2_leaf_587 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hsL hsR =>
          s2_leaf_588 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        split_s (mid := ((3080192 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_589 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_590 hf cd hbL hbR hRL hRR hsL hsR hsum))))
    (fun hRL hRR =>
    split_b (mid := ((10223616 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((10223616 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_s (mid := ((3080192 : Int) : ℝ) / (Q : ℝ)) hsL hsR
          (fun hsL hsR =>
          s2_leaf_591 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hsL hsR =>
          s2_leaf_592 hf cd hbL hbR hRL hRR hsL hsR hsum))
        (fun hRL hRR =>
        s2_leaf_593 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      s2_leaf_594 hf cd hbL hbR hRL hRR hsL hsR hsum))

private theorem s2_sub_45 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((13631488 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((13631488 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((27262976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  s2_leaf_595 hf cd hbL hbR hRL hRR hsL hsR hsum

private theorem s2_sub_46 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((13631488 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((27262976 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((27262976 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((13631488 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_b (mid := ((20447232 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((6815744 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        split_b (mid := ((17039360 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          split_R (mid := ((3407872 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            split_s (mid := ((3080192 : Int) : ℝ) / (Q : ℝ)) hsL hsR
              (fun hsL hsR =>
              s2_leaf_596 hf cd hbL hbR hRL hRR hsL hsR hsum)
              (fun hsL hsR =>
              s2_leaf_597 hf cd hbL hbR hRL hRR hsL hsR hsum))
            (fun hRL hRR =>
            s2_leaf_598 hf cd hbL hbR hRL hRR hsL hsR hsum))
          (fun hbL hbR =>
          split_R (mid := ((3407872 : Int) : ℝ) / (Q : ℝ)) hRL hRR
            (fun hRL hRR =>
            s2_leaf_599 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hRL hRR =>
            s2_leaf_600 hf cd hbL hbR hRL hRR hsL hsR hsum)))
        (fun hRL hRR =>
        s2_leaf_601 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      split_R (mid := ((6815744 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s2_leaf_602 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s2_leaf_603 hf cd hbL hbR hRL hRR hsL hsR hsum)))
    (fun hRL hRR =>
    s2_leaf_604 hf cd hbL hbR hRL hRR hsL hsR hsum)

private theorem s2_sub_47 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((27262976 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((27262976 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((54525952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  s2_leaf_605 hf cd hbL hbR hRL hRR hsL hsR hsum

private theorem s2_sub_48 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((27262976 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((54525952 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((54525952 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_R (mid := ((27262976 : Int) : ℝ) / (Q : ℝ)) hRL hRR
    (fun hRL hRR =>
    split_b (mid := ((40894464 : Int) : ℝ) / (Q : ℝ)) hbL hbR
      (fun hbL hbR =>
      split_R (mid := ((13631488 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        s2_leaf_606 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hRL hRR =>
        s2_leaf_607 hf cd hbL hbR hRL hRR hsL hsR hsum))
      (fun hbL hbR =>
      s2_leaf_608 hf cd hbL hbR hRL hRR hsL hsR hsum))
    (fun hRL hRR =>
    s2_leaf_609 hf cd hbL hbR hRL hRR hsL hsR hsum)

private theorem s2_sub_49 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((54525952 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((54525952 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((109051904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((27262976 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_R (mid := ((81788928 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      s2_leaf_610 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hRL hRR =>
      split_b (mid := ((13631488 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_R (mid := ((95420416 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s2_leaf_611 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          split_b (mid := ((6815744 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            s2_leaf_612 hf cd hbL hbR hRL hRR hsL hsR hsum)
            (fun hbL hbR =>
            match tighten_box_int (m0i := 240123904) (bL := 6815744) (bR := 13631488) (RL := 95420416) (RR := 109051904) (sL := 0) (sR := 6160384) (bRe := 13631488) (RRe := 102236160) (sRe := 6160384) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
            | ⟨hbR', hRR', hsR'⟩ => s2_leaf_613 hf cd hbL hbR' hRL hRR' hsL hsR' hsum)))
        (fun hbL hbR =>
        split_b (mid := ((20447232 : Int) : ℝ) / (Q : ℝ)) hbL hbR
          (fun hbL hbR =>
          match tighten_box_int (m0i := 240123904) (bL := 13631488) (bR := 20447232) (RL := 81788928) (RR := 109051904) (sL := 0) (sR := 6160384) (bRe := 20447232) (RRe := 95420416) (sRe := 6160384) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
          | ⟨hbR', hRR', hsR'⟩ => s2_leaf_614 hf cd hbL hbR' hRL hRR' hsL hsR' hsum)
          (fun hbL hbR =>
          match tighten_box_int (m0i := 240123904) (bL := 20447232) (bR := 27262976) (RL := 81788928) (RR := 109051904) (sL := 0) (sR := 6160384) (bRe := 27262976) (RRe := 88604672) (sRe := 6160384) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
          | ⟨hbR', hRR', hsR'⟩ => s2_leaf_615 hf cd hbL hbR' hRL hRR' hsL hsR' hsum))))
    (fun hbL hbR =>
    split_R (mid := ((68157440 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_b (mid := ((40894464 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        s2_leaf_616 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hbL hbR =>
        split_R (mid := ((61341696 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s2_leaf_617 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          match tighten_box_int (m0i := 240123904) (bL := 40894464) (bR := 54525952) (RL := 61341696) (RR := 68157440) (sL := 0) (sR := 6160384) (bRe := 47710208) (RRe := 68157440) (sRe := 6160384) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
          | ⟨hbR', hRR', hsR'⟩ => s2_leaf_618 hf cd hbL hbR' hRL hRR' hsL hsR' hsum)))
      (fun hRL hRR =>
      split_b (mid := ((34078720 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        match tighten_box_int (m0i := 240123904) (bL := 27262976) (bR := 34078720) (RL := 68157440) (RR := 109051904) (sL := 0) (sR := 6160384) (bRe := 34078720) (RRe := 81788928) (sRe := 6160384) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
        | ⟨hbR', hRR', hsR'⟩ => s2_leaf_619 hf cd hbL hbR' hRL hRR' hsL hsR' hsum)
        (fun hbL hbR =>
        match tighten_box_int (m0i := 240123904) (bL := 34078720) (bR := 54525952) (RL := 68157440) (RR := 109051904) (sL := 0) (sR := 6160384) (bRe := 40894464) (RRe := 74973184) (sRe := 6160384) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
        | ⟨hbR', hRR', hsR'⟩ => s2_leaf_620 hf cd hbL hbR' hRL hRR' hsL hsR' hsum)))

private theorem s2_sub_50 {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hbL : ((54525952 : Int) : ℝ) / (Q : ℝ) ≤ cd.b) (hbR : cd.b ≤ ((109051904 : Int) : ℝ) / (Q : ℝ))
    (hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R) (hRR : cd.R ≤ ((109051904 : Int) : ℝ) / (Q : ℝ))
    (hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in) (hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ))
    (hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ)) : False :=
  split_b (mid := ((81788928 : Int) : ℝ) / (Q : ℝ)) hbL hbR
    (fun hbL hbR =>
    split_R (mid := ((27262976 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      s2_leaf_621 hf cd hbL hbR hRL hRR hsL hsR hsum)
      (fun hRL hRR =>
      split_b (mid := ((68157440 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        split_R (mid := ((40894464 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s2_leaf_622 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          split_b (mid := ((61341696 : Int) : ℝ) / (Q : ℝ)) hbL hbR
            (fun hbL hbR =>
            match tighten_box_int (m0i := 240123904) (bL := 54525952) (bR := 61341696) (RL := 40894464) (RR := 109051904) (sL := 0) (sR := 6160384) (bRe := 61341696) (RRe := 54525952) (sRe := 6160384) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
            | ⟨hbR', hRR', hsR'⟩ => s2_leaf_623 hf cd hbL hbR' hRL hRR' hsL hsR' hsum)
            (fun hbL hbR =>
            match tighten_box_int (m0i := 240123904) (bL := 61341696) (bR := 68157440) (RL := 40894464) (RR := 109051904) (sL := 0) (sR := 6160384) (bRe := 68157440) (RRe := 47710208) (sRe := 6160384) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
            | ⟨hbR', hRR', hsR'⟩ => s2_leaf_624 hf cd hbL hbR' hRL hRR' hsL hsR' hsum)))
        (fun hbL hbR =>
        split_R (mid := ((34078720 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s2_leaf_625 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          match tighten_box_int (m0i := 240123904) (bL := 68157440) (bR := 81788928) (RL := 34078720) (RR := 109051904) (sL := 0) (sR := 6160384) (bRe := 74973184) (RRe := 40894464) (sRe := 6160384) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
          | ⟨hbR', hRR', hsR'⟩ => s2_leaf_626 hf cd hbL hbR' hRL hRR' hsL hsR' hsum))))
    (fun hbL hbR =>
    split_R (mid := ((13631488 : Int) : ℝ) / (Q : ℝ)) hRL hRR
      (fun hRL hRR =>
      split_b (mid := ((95420416 : Int) : ℝ) / (Q : ℝ)) hbL hbR
        (fun hbL hbR =>
        s2_leaf_627 hf cd hbL hbR hRL hRR hsL hsR hsum)
        (fun hbL hbR =>
        split_R (mid := ((6815744 : Int) : ℝ) / (Q : ℝ)) hRL hRR
          (fun hRL hRR =>
          s2_leaf_628 hf cd hbL hbR hRL hRR hsL hsR hsum)
          (fun hRL hRR =>
          match tighten_box_int (m0i := 240123904) (bL := 95420416) (bR := 109051904) (RL := 6815744) (RR := 13631488) (sL := 0) (sR := 6160384) (bRe := 102236160) (RRe := 13631488) (sRe := 6160384) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
          | ⟨hbR', hRR', hsR'⟩ => s2_leaf_629 hf cd hbL hbR' hRL hRR' hsL hsR' hsum)))
      (fun hRL hRR =>
      split_R (mid := ((20447232 : Int) : ℝ) / (Q : ℝ)) hRL hRR
        (fun hRL hRR =>
        match tighten_box_int (m0i := 240123904) (bL := 81788928) (bR := 109051904) (RL := 13631488) (RR := 20447232) (sL := 0) (sR := 6160384) (bRe := 95420416) (RRe := 20447232) (sRe := 6160384) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
        | ⟨hbR', hRR', hsR'⟩ => s2_leaf_630 hf cd hbL hbR' hRL hRR' hsL hsR' hsum)
        (fun hRL hRR =>
        match tighten_box_int (m0i := 240123904) (bL := 81788928) (bR := 109051904) (RL := 20447232) (RR := 109051904) (sL := 0) (sR := 6160384) (bRe := 88604672) (RRe := 27262976) (sRe := 6160384) cd.ha hsum hbL hbR hRL hRR hsL hsR (by decide) with
        | ⟨hbR', hRR', hsR'⟩ => s2_leaf_631 hf cd hbL hbR' hRL hRR' hsL hsR' hsum)))

/-- **Stage 2 Theorem**: No admissible canonical polynomial can satisfy
    `s_in ≤ 47 / 1000` and `a + b + R + s_in ≤ 229 / 125`. -/
theorem stage2_contradiction {f : Polynomial ℝ} (hf : Admissible f) (cd : CanonicalData f)
    (hs_hi : cd.s_in ≤ 47 / 1000)
    (hsum_raw : cd.a + cd.b + cd.R + cd.s_in ≤ 229 / 125) : False := by
  have hQ : (Q : ℝ) = 131072000 := by norm_num [Q]
  have hsum : cd.a + cd.b + cd.R + cd.s_in ≤ ((240123904 : Int) : ℝ) / (Q : ℝ) := by
    rw [hQ]; push_cast; linarith
  have hbL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.b := by simp; exact cd.hb0
  have hbR : cd.b ≤ ((109051904 : Int) : ℝ) / (Q : ℝ) := by
    rw [hQ]; push_cast; linarith [cd.ha, cd.hR, cd.hs]
  have hRL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.R := by simp; exact cd.hR
  have hRR : cd.R ≤ ((109051904 : Int) : ℝ) / (Q : ℝ) := by
    rw [hQ]; push_cast; linarith [cd.ha, cd.hb0, cd.hs]
  have hsL : ((0 : Int) : ℝ) / (Q : ℝ) ≤ cd.s_in := by simp; exact cd.hs
  have hsR : cd.s_in ≤ ((6160384 : Int) : ℝ) / (Q : ℝ) := by
    rw [hQ]; push_cast; linarith
  exact split_b (mid := ((54525952 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => split_R (mid := ((54525952 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_b (mid := ((27262976 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => split_R (mid := ((27262976 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_b (mid := ((13631488 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => split_R (mid := ((13631488 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_b (mid := ((6815744 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => split_R (mid := ((6815744 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_b (mid := ((3407872 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => split_R (mid := ((3407872 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_s (mid := ((3080192 : Int) : ℝ) / (Q : ℝ)) hsL hsR (fun hsL hsR => split_b (mid := ((1703936 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => split_R (mid := ((1703936 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_s (mid := ((1540096 : Int) : ℝ) / (Q : ℝ)) hsL hsR (fun hsL hsR => s2_sub_0 hf cd hbL hbR hRL hRR hsL hsR hsum) (fun hsL hsR => s2_sub_1 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hRL hRR => s2_sub_2 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hbL hbR => split_R (mid := ((1703936 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_s (mid := ((1540096 : Int) : ℝ) / (Q : ℝ)) hsL hsR (fun hsL hsR => split_b (mid := ((2555904 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR (fun hsL hsR => split_b (mid := ((2129920 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => s2_sub_3 hf cd hbL hbR hRL hRR hsL hsR hsum) (fun hbL hbR => s2_sub_4 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hsL hsR => s2_sub_5 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hRL hRR => s2_sub_6 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hbL hbR => split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR (fun hsL hsR => split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_b (mid := ((2981888 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR (fun hsL hsR => s2_sub_7 hf cd hbL hbR hRL hRR hsL hsR hsum) (fun hsL hsR => s2_sub_8 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hbL hbR => split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR (fun hsL hsR => split_R (mid := ((212992 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_b (mid := ((3194880 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR (fun hsL hsR => split_b (mid := ((3088384 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => s2_sub_9 hf cd hbL hbR hRL hRR hsL hsR hsum) (fun hbL hbR => s2_sub_10 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hsL hsR => s2_sub_11 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hbL hbR => split_s (mid := ((192512 : Int) : ℝ) / (Q : ℝ)) hsL hsR (fun hsL hsR => split_R (mid := ((106496 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => s2_sub_12 hf cd hbL hbR hRL hRR hsL hsR hsum) (fun hRL hRR => s2_sub_13 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hsL hsR => s2_sub_14 hf cd hbL hbR hRL hRR hsL hsR hsum))) (fun hRL hRR => s2_sub_15 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hsL hsR => s2_sub_16 hf cd hbL hbR hRL hRR hsL hsR hsum))) (fun hRL hRR => s2_sub_17 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hsL hsR => s2_sub_18 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hRL hRR => s2_sub_19 hf cd hbL hbR hRL hRR hsL hsR hsum))) (fun hsL hsR => s2_sub_20 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hRL hRR => s2_sub_21 hf cd hbL hbR hRL hRR hsL hsR hsum))) (fun hsL hsR => s2_sub_22 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hRL hRR => s2_sub_23 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hbL hbR => split_R (mid := ((3407872 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_s (mid := ((3080192 : Int) : ℝ) / (Q : ℝ)) hsL hsR (fun hsL hsR => split_b (mid := ((5111808 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => split_R (mid := ((1703936 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_s (mid := ((1540096 : Int) : ℝ) / (Q : ℝ)) hsL hsR (fun hsL hsR => split_b (mid := ((4259840 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR (fun hsL hsR => split_b (mid := ((3833856 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR (fun hsL hsR => split_b (mid := ((3620864 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => s2_sub_24 hf cd hbL hbR hRL hRR hsL hsR hsum) (fun hbL hbR => s2_sub_25 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hsL hsR => s2_sub_26 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hRL hRR => s2_sub_27 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hbL hbR => s2_sub_28 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hsL hsR => s2_sub_29 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hRL hRR => s2_sub_30 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hbL hbR => split_R (mid := ((851968 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_s (mid := ((770048 : Int) : ℝ) / (Q : ℝ)) hsL hsR (fun hsL hsR => split_R (mid := ((425984 : Int) : ℝ) / (Q : ℝ)) hRL hRR (fun hRL hRR => split_b (mid := ((4685824 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => s2_sub_31 hf cd hbL hbR hRL hRR hsL hsR hsum) (fun hbL hbR => split_s (mid := ((385024 : Int) : ℝ) / (Q : ℝ)) hsL hsR (fun hsL hsR => split_b (mid := ((4898816 : Int) : ℝ) / (Q : ℝ)) hbL hbR (fun hbL hbR => s2_sub_32 hf cd hbL hbR hRL hRR hsL hsR hsum) (fun hbL hbR => s2_sub_33 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hsL hsR => s2_sub_34 hf cd hbL hbR hRL hRR hsL hsR hsum))) (fun hRL hRR => s2_sub_35 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hsL hsR => s2_sub_36 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hRL hRR => s2_sub_37 hf cd hbL hbR hRL hRR hsL hsR hsum))) (fun hsL hsR => s2_sub_38 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hRL hRR => s2_sub_39 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hbL hbR => s2_sub_40 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hsL hsR => s2_sub_41 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hRL hRR => s2_sub_42 hf cd hbL hbR hRL hRR hsL hsR hsum))) (fun hRL hRR => s2_sub_43 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hbL hbR => s2_sub_44 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hRL hRR => s2_sub_45 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hbL hbR => s2_sub_46 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hRL hRR => s2_sub_47 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hbL hbR => s2_sub_48 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hRL hRR => s2_sub_49 hf cd hbL hbR hRL hRR hsL hsR hsum)) (fun hbL hbR => s2_sub_50 hf cd hbL hbR hRL hRR hsL hsR hsum)

end Erdos1038.Stage2Tree
