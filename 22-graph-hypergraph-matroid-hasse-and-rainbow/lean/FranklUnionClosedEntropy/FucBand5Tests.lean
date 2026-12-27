/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucBand5Data0
import FranklUnionClosedEntropy.FucBand5Data1
import FranklUnionClosedEntropy.FucBand5Data2
import FranklUnionClosedEntropy.FucBand5Data3
import FranklUnionClosedEntropy.FucBand5Data4
import FranklUnionClosedEntropy.FucBand5Data5
import FranklUnionClosedEntropy.FucBand5Data6
import FranklUnionClosedEntropy.FucBand5Data7
import FranklUnionClosedEntropy.FucBand5Data8
import FranklUnionClosedEntropy.FucBand5Data9
import FranklUnionClosedEntropy.FucBand5Data10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace FranklUnionClosedEntropy.Band5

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
  |  4, 0 => mixRow_32 j |  4, 1 => mixRow_33 j |  4, 2 => mixRow_34 j |  4, 3 => mixRow_35 j
  |  4, 4 => mixRow_36 j |  4, 5 => mixRow_37 j |  4, 6 => mixRow_38 j |  4, 7 => mixRow_39 j
  |  5, 0 => mixRow_40 j |  5, 1 => mixRow_41 j |  5, 2 => mixRow_42 j |  5, 3 => mixRow_43 j
  |  5, 4 => mixRow_44 j |  5, 5 => mixRow_45 j |  5, 6 => mixRow_46 j |  5, 7 => mixRow_47 j
  |  6, 0 => mixRow_48 j |  6, 1 => mixRow_49 j |  6, 2 => mixRow_50 j |  6, 3 => mixRow_51 j
  |  6, 4 => mixRow_52 j |  6, 5 => mixRow_53 j |  6, 6 => mixRow_54 j |  6, 7 => mixRow_55 j
  |  7, 0 => mixRow_56 j |  7, 1 => mixRow_57 j |  7, 2 => mixRow_58 j |  7, 3 => mixRow_59 j
  |  7, 4 => mixRow_60 j |  7, 5 => mixRow_61 j |  7, 6 => mixRow_62 j |  7, 7 => mixRow_63 j
  |  8, 0 => mixRow_64 j |  8, 1 => mixRow_65 j |  8, 2 => mixRow_66 j |  8, 3 => mixRow_67 j
  |  8, 4 => mixRow_68 j |  8, 5 => mixRow_69 j |  8, 6 => mixRow_70 j |  8, 7 => mixRow_71 j
  |  9, 0 => mixRow_72 j |  9, 1 => mixRow_73 j |  9, 2 => mixRow_74 j |  9, 3 => mixRow_75 j
  |  9, 4 => mixRow_76 j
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
  |  5, 0 => witRow_40 k |  5, 1 => witRow_41 k |  5, 2 => witRow_42 k |  5, 3 => witRow_43 k
  |  5, 4 => witRow_44 k |  5, 5 => witRow_45 k |  5, 6 => witRow_46 k |  5, 7 => witRow_47 k
  |  6, 0 => witRow_48 k |  6, 1 => witRow_49 k |  6, 2 => witRow_50 k |  6, 3 => witRow_51 k
  |  6, 4 => witRow_52 k |  6, 5 => witRow_53 k |  6, 6 => witRow_54 k |  6, 7 => witRow_55 k
  |  7, 0 => witRow_56 k |  7, 1 => witRow_57 k |  7, 2 => witRow_58 k |  7, 3 => witRow_59 k
  |  7, 4 => witRow_60 k |  7, 5 => witRow_61 k |  7, 6 => witRow_62 k |  7, 7 => witRow_63 k
  |  8, 0 => witRow_64 k |  8, 1 => witRow_65 k |  8, 2 => witRow_66 k |  8, 3 => witRow_67 k
  |  8, 4 => witRow_68 k |  8, 5 => witRow_69 k |  8, 6 => witRow_70 k |  8, 7 => witRow_71 k
  |  9, 0 => witRow_72 k |  9, 1 => witRow_73 k |  9, 2 => witRow_74 k |  9, 3 => witRow_75 k
  |  9, 4 => witRow_76 k |  9, 5 => witRow_77 k |  9, 6 => witRow_78 k |  9, 7 => witRow_79 k
  | 10, 0 => witRow_80 k | 10, 1 => witRow_81 k | 10, 2 => witRow_82 k | 10, 3 => witRow_83 k
  | 10, 4 => witRow_84 k | 10, 5 => witRow_85 k | 10, 6 => witRow_86 k | 10, 7 => witRow_87 k
  | 11, 0 => witRow_88 k | 11, 1 => witRow_89 k | 11, 2 => witRow_90 k | 11, 3 => witRow_91 k
  | 11, 4 => witRow_92 k | 11, 5 => witRow_93 k | 11, 6 => witRow_94 k | 11, 7 => witRow_95 k
  | 12, 0 => witRow_96 k | 12, 1 => witRow_97 k | 12, 2 => witRow_98 k | 12, 3 => witRow_99 k
  | 12, 4 => witRow_100 k | 12, 5 => witRow_101 k | 12, 6 => witRow_102 k | 12, 7 => witRow_103 k
  | 13, 0 => witRow_104 k | 13, 1 => witRow_105 k | 13, 2 => witRow_106 k | 13, 3 => witRow_107 k
  | 13, 4 => witRow_108 k | 13, 5 => witRow_109 k | 13, 6 => witRow_110 k | 13, 7 => witRow_111 k
  | 14, 0 => witRow_112 k | 14, 1 => witRow_113 k
  | _, _ => none

def data : BandData where
  loNum := 430
  hiNum := 670
  K := 77
  V := 114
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

lemma hnodes_chk : checkRange (fun k => decide (77 ≤ k) || checkNode data k) 7 0 = true := by decide
lemma hinter_chk : checkRange (fun j => decide (76 ≤ j) || checkInterval data j) 7 0 = true := by decide
lemma hverts_chk : checkRange (fun v => decide (114 ≤ v) || checkVertPos data v) 7 0 = true := by decide

def checkVRow (j : ℕ) : Bool :=
  if 114 ≤ j then true
  else checkRange (fun k => decide (j < k) || checkVPair (vert j) (vert k) (wit j k)) 7 0

def checkNRow (i : ℕ) : Bool :=
  if 77 ≤ i then true
  else checkRange (fun j => decide (j < i ∨ 77 ≤ j) || checkNodePair data i j) 7 0

end FranklUnionClosedEntropy.Band5
