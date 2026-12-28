module
public import Mathlib.Data.List.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdf


def binarySteps (n : ℕ) : List ℕ → ℕ :=
  Nat.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0)
    (fun k prev xs =>
       match xs.find? (fun x => x.testBit k) with
       | none => prev xs
       | some p => 1 + prev (xs.map fun x => if x.testBit k then x ^^^ p else x)) n

def evaluate (l : List Int) (x : Int) := l.foldr (fun a b => a+x*b) 0

theorem model49 :
    let f : List Int := [16, -8, 14, -7, -2, 1]
    evaluate f 0 = 4^2 ∧ evaluate f (2) = 0 ∧
    binarySteps 10 [13, 292, 21, 88, 8, 128, 420, 16, 528, 5] = 7 ∧ 10 - 7 = 3 := by decide

theorem model65 :
    let f : List Int := [16, -8, -2, -7, 0, 1]
    evaluate f 0 = 4^2 ∧ evaluate f (1) = 0 ∧
    binarySteps 13 [6035, 3057, 1037, 4762, 5523, 63, 1024, 1040, 6033, 4081, 32, 4192, 61] = 10 ∧ 13 - 10 = 3 := by decide

theorem model80 :
    let f : List Int := [36, 162, 238, 127, 24, 1]
    evaluate f 0 = 6^2 ∧ evaluate f (-2) = 0 ∧
    binarySteps 16 [7, 49664, 49912, 1024, 61960, 8, 13862, 5638, 12336, 18765, 64, 41222, 192, 32832, 13921, 29952] = 13 ∧ 16 - 13 = 3 := by decide

theorem model153 :
    let f : List Int := [4, -4, 6, -6, -1, 1]
    evaluate f 0 = 2^2 ∧ evaluate f (1) = 0 ∧
    binarySteps 9 [107, 315, 374, 64, 16, 477, 256, 384, 299] = 6 ∧ 9 - 6 = 3 := by decide

theorem model154 :
    let f : List Int := [4, -2, 0, 0, -2, 1]
    evaluate f 0 = 2^2 ∧ evaluate f (2) = 0 ∧
    binarySteps 7 [57, 31, 127, 57, 32, 64, 63] = 4 ∧ 7 - 4 = 3 := by decide

theorem model162 :
    let f : List Int := [1, -5, -2, 2, 3, 1]
    evaluate f 0 = 1^2 ∧ evaluate f (1) = 0 ∧
    binarySteps 7 [57, 127, 31, 57, 64, 32, 63] = 4 ∧ 7 - 4 = 3 := by decide

theorem model163 :
    let f : List Int := [4, 14, -24, 16, -6, 1]
    evaluate f 0 = 2^2 ∧ evaluate f (2) = 0 ∧
    binarySteps 7 [89, 89, 45, 16, 96, 32, 41] = 5 ∧ 7 - 5 = 2 := by decide

theorem model177 :
    let f : List Int := [16, -56, -56, -4, 6, 1]
    evaluate f 0 = 4^2 ∧ evaluate f (-2) = 0 ∧
    binarySteps 9 [350, 350, 150, 64, 8, 128, 256, 414, 19] = 6 ∧ 9 - 6 = 3 := by decide

theorem model178 :
    let f : List Int := [144, 120, -84, -38, 2, 1]
    evaluate f 0 = 12^2 ∧ evaluate f (6) = 0 ∧
    binarySteps 13 [1038, 5202, 8117, 4075, 7325, 64, 256, 6547, 6656, 2560, 512, 5071, 4911] = 11 ∧ 13 - 11 = 2 := by decide

theorem model186 :
    let f : List Int := [1681, 3239, 2087, 541, 53, 1]
    evaluate f 0 = 41^2 ∧ evaluate f (-41) = 0 ∧
    binarySteps 18 [261152, 164630, 261168, 32, 158518, 576, 256, 768, 173791, 10240, 8192, 6144, 52729, 49152, 147456, 32768, 261136, 249158] = 14 ∧ 18 - 14 = 4 := by decide

end Qdf
