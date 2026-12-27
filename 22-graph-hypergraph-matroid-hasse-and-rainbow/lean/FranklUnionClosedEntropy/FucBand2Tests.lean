/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucBand2Data0
import FranklUnionClosedEntropy.FucBand2Data1
import FranklUnionClosedEntropy.FucBand2Data2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace FranklUnionClosedEntropy.Band2

def mix (i j : ℕ) : List (ℕ × ℕ) :=
  match i / 8, i % 8 with
  |  0, 0 => mixRow_0 j |  0, 1 => mixRow_1 j |  0, 2 => mixRow_2 j |  0, 3 => mixRow_3 j
  |  0, 4 => mixRow_4 j |  0, 5 => mixRow_5 j |  0, 6 => mixRow_6 j |  0, 7 => mixRow_7 j
  |  1, 0 => mixRow_8 j |  1, 1 => mixRow_9 j |  1, 2 => mixRow_10 j |  1, 3 => mixRow_11 j
  |  1, 4 => mixRow_12 j |  1, 5 => mixRow_13 j |  1, 6 => mixRow_14 j |  1, 7 => mixRow_15 j
  |  2, 0 => mixRow_16 j |  2, 1 => mixRow_17 j |  2, 2 => mixRow_18 j |  2, 3 => mixRow_19 j
  |  2, 4 => mixRow_20 j |  2, 5 => mixRow_21 j |  2, 6 => mixRow_22 j |  2, 7 => mixRow_23 j
  |  3, 0 => mixRow_24 j |  3, 1 => mixRow_25 j |  3, 2 => mixRow_26 j |  3, 3 => mixRow_27 j
  |  3, 4 => mixRow_28 j |  3, 5 => mixRow_29 j |  3, 6 => mixRow_30 j |  3, 7 => mixRow_31 j
  |  4, 0 => mixRow_32 j |  4, 1 => mixRow_33 j
  | _, _ => []

def wit (j k : ℕ) : Option Vec6 :=
  match j / 8, j % 8 with
  |  0, 0 => witRow_0 k |  0, 1 => witRow_1 k |  0, 2 => witRow_2 k |  0, 3 => witRow_3 k
  |  0, 4 => witRow_4 k |  0, 5 => witRow_5 k |  0, 6 => witRow_6 k |  0, 7 => witRow_7 k
  |  1, 0 => witRow_8 k |  1, 1 => witRow_9 k |  1, 2 => witRow_10 k |  1, 3 => witRow_11 k
  |  1, 4 => witRow_12 k |  1, 5 => witRow_13 k |  1, 6 => witRow_14 k |  1, 7 => witRow_15 k
  |  2, 0 => witRow_16 k |  2, 1 => witRow_17 k |  2, 2 => witRow_18 k |  2, 3 => witRow_19 k
  |  2, 4 => witRow_20 k |  2, 5 => witRow_21 k |  2, 6 => witRow_22 k |  2, 7 => witRow_23 k
  |  3, 0 => witRow_24 k |  3, 1 => witRow_25 k |  3, 2 => witRow_26 k |  3, 3 => witRow_27 k
  |  3, 4 => witRow_28 k |  3, 5 => witRow_29 k |  3, 6 => witRow_30 k |  3, 7 => witRow_31 k
  |  4, 0 => witRow_32 k |  4, 1 => witRow_33 k |  4, 2 => witRow_34 k |  4, 3 => witRow_35 k
  |  4, 4 => witRow_36 k |  4, 5 => witRow_37 k |  4, 6 => witRow_38 k |  4, 7 => witRow_39 k
  |  5, 0 => witRow_40 k
  | _, _ => none

def data : BandData where
  loNum := 65
  hiNum := 140
  K := 34
  V := 41
  node := node
  tmid := tmid
  eLo := eLo
  eHi := eHi
  err := err
  priceA := priceA
  priceF := priceF
  priceG := priceG
  vert := vert
  mix := mix

lemma checkRange_succ {P : ℕ → Bool} {d lo : ℕ}
    (h1 : checkRange P d lo = true) (h2 : checkRange P d (lo + 2 ^ d) = true) :
    checkRange P (d + 1) lo = true := by
  simp only [checkRange, Bool.and_eq_true]; exact ⟨h1, h2⟩

lemma hnodes_chk : checkRange (fun k => decide (34 ≤ k) || checkNode data k) 6 0 = true := by decide
lemma hinter_chk : checkRange (fun j => decide (33 ≤ j) || checkInterval data j) 6 0 = true := by decide
lemma hverts_chk : checkRange (fun v => decide (41 ≤ v) || checkVertPos data v) 6 0 = true := by decide

def checkVRow (j : ℕ) : Bool :=
  if 41 ≤ j then true
  else checkRange (fun k => decide (j < k) || checkVPair (vert j) (vert k) (wit j k)) 6 0

def checkNRow (i : ℕ) : Bool :=
  if 34 ≤ i then true
  else checkRange (fun j => decide (j < i ∨ 34 ≤ j) || checkNodePair data i j) 6 0

end FranklUnionClosedEntropy.Band2
