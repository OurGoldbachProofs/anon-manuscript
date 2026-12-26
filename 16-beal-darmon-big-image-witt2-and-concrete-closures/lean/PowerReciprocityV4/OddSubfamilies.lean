import PowerReciprocityV3.OddSymbols

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000

namespace DiagonalPrimeClasses
open OddHilbert

/-- Return the distinct allowed p-th power characters at a restrictive prime. -/
def characters (p l : ℕ) : List ℕ :=
  let h := (l-1)/p
  let values := (List.range l).map fun i => ((l + i^p % l - 2)^h) % l
  (1 :: values).eraseDups

def exactSet (p l : ℕ) (xs : List ℕ) : Prop :=
  let ys := characters p l
  ys.length = xs.length ∧ xs.Nodup ∧ ∀ x ∈ xs, x ∈ ys

instance (p l : ℕ) (xs : List ℕ) : Decidable (exactSet p l xs) := by
  unfold exactSet
  infer_instance

theorem twist11 : witness 11 331 62 74 7 10 [1, 5, 1, 7, 2, 8, 8, 5, 1, 7, 10] := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

#print axioms twist11

theorem twist13 : witness 13 4421 162 616 8 5 [8, 10, 1, 6, 4, 4, 10, 12, 10, 12, 0, 7, 7] := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

#print axioms twist13

theorem twist17 : witness 17 1429 32 301 13 0 [12, 15, 16, 6, 11, 13, 15, 11, 8, 13, 4, 9, 10, 1, 1, 1, 7] := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

#print axioms twist17

theorem twist29 : witness 29 3191 67 10 13 2 [28, 25, 14, 23, 13, 20, 17, 6, 13, 24, 15, 26, 25, 10, 7, 7, 15, 28, 27, 7, 8, 24, 5, 17, 28, 6, 23, 11, 21] := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

#print axioms twist29

theorem twist31 : witness 31 683 32 3 25 3 [12, 16, 1, 11, 21, 30, 17, 25, 2, 20, 16, 17, 30, 6, 0, 19, 4, 30, 21, 10, 7, 22, 24, 5, 9, 20, 19, 30, 25, 26, 1] := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

#print axioms twist31

theorem congruence11 (q : ℕ) (h : q ≡ 2 [MOD 11*11]) : forced 11 q :=
  forceZero (by decide +kernel) (h.pow _)

#print axioms congruence11

theorem localSets11 :
    exactSet 11 23 [1, 4, 9] ∧
    exactSet 11 67 [1, 24, 25, 40, 59, 64] ∧
    exactSet 11 89 [1, 2, 16, 39, 45, 64, 78] ∧
    exactSet 11 419 [1, 13, 59, 69, 102, 129, 152, 300, 334, 348] := by
  decide +kernel

#print axioms localSets11

theorem congruence13 (q : ℕ) (h : q ≡ 2 [MOD 13*13]) : forced 13 q :=
  forceZero (by decide +kernel) (h.pow _)

#print axioms congruence13

theorem localSets13 :
    exactSet 13 53 [1, 15, 16, 24, 28] ∧
    exactSet 13 79 [1, 8, 18, 22, 52, 64] ∧
    exactSet 13 131 [1, 45, 62, 63, 84, 99, 107, 112, 113] ∧
    exactSet 13 157 [1, 14, 39, 46, 93, 99, 101, 108, 153] ∧
    exactSet 13 547 [1, 46, 237, 261, 293, 353, 375, 440, 475, 509, 517, 519] := by
  decide +kernel

#print axioms localSets13

theorem congruence17 (q : ℕ) (h : q ≡ 2 [MOD 17*17]) : forced 17 q :=
  forceZero (by decide +kernel) (h.pow _)

#print axioms congruence17

theorem localSets17 :
    exactSet 17 103 [1, 8, 9, 14, 64, 76] ∧
    exactSet 17 137 [1, 56, 59, 60, 72, 119, 122, 123] ∧
    exactSet 17 239 [1, 6, 22, 40, 67, 71, 75, 101, 132, 216] ∧
    exactSet 17 307 [1, 9, 24, 64, 102, 105, 216, 235, 272, 273, 280, 304] ∧
    exactSet 17 409 [1, 5, 6, 25, 30, 36, 69, 82, 89, 125, 150, 180, 216, 345] ∧
    exactSet 17 443 [1, 59, 67, 123, 169, 209, 225, 267, 270, 324, 370, 409, 425] ∧
    exactSet 17 647 [1, 43, 53, 67, 221, 293, 300, 306, 316, 338, 372, 445, 468, 555, 573, 607] ∧
    exactSet 17 919 [1, 58, 162, 206, 229, 234, 284, 288, 305, 338, 416, 512, 607, 703, 706, 849] ∧
    exactSet 17 953 [1, 16, 134, 238, 256, 276, 417, 443, 604, 732, 770, 802, 884, 889, 949] := by
  decide +kernel

#print axioms localSets17

end DiagonalPrimeClasses
