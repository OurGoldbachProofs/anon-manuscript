import TwistCompatibility.Genus2.PadicGeneral.Sextic
import TwistCompatibility.Genus2.PadicGeneral.RamifiedH

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral
open Elliptic.Odd
open scoped Classical
local notation "𝔽" => ZMod 2
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y : ℚ_[p]} {z : Fin 5 → SC}
open Family (V Fiber)
open Local.Orbit (Mat J J_sq)
open Matrix hiding J
open Local.Orbit (Congruent form nilReps tally)

namespace Pairs

/-- One member of the third pair is at infinity. -/
def star (a b c : 𝔽) : Edges :=
  ![![0,a,0,0,c],![a,0,0,0,c],![0,0,0,b,c],![0,0,b,0,c],![c,c,c,c,0]]

def op (a b c : 𝔽) : Mat :=
  !![a+c,a+c,c,c; a+c,a+c,c,c; c,c,b+c,b+c; c,c,b+c,b+c]

theorem recipe (t a b c : 𝔽) :
    transfer (t+c) (star a b c) = t • (1 : Mat) + op a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transfer,columns,op,star,Matrix.mul_apply,
    J_entry,Fin.sum_univ_succ] <;> grind

theorem square_zero (a b c : 𝔽) : op a b c * op a b c = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [op,Matrix.mul_apply,Fin.sum_univ_succ] <;> grind

theorem unchanged (a b c : 𝔽) : J * op a b c = op a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [op,Matrix.mul_apply,Fin.sum_univ_succ,J_entry] <;> grind

theorem square (t a b c : 𝔽) :
    transfer (t+c) (star a b c) * transfer (t+c) (star a b c) = t • (1 : Mat) := by
  rw [recipe]
  rcases (by decide +kernel : ∀ t : 𝔽, t = 0 ∨ t = 1) t with rfl|rfl
  · simp [square_zero]
  simp only [one_smul,mul_add,mul_one,add_mul,one_mul,square_zero,add_zero,
    add_assoc,CharTwo.add_self_eq_zero]

def label (a b c : 𝔽) : ℕ := if a = 0 then
    (if b = 0 then (if c = 0 then 0 else 1) else (if c = 0 then 1 else 7))
  else if b = 0 then (if c = 0 then 1 else 7) else (if c = 0 then 7 else 6)

def code (a b c : 𝔽) : ℕ := if a = 0 then
    (if b = 0 then (if c = 0 then 0 else 1023) else (if c = 0 then 896 else 127))
  else if b = 0 then (if c = 0 then 19 else 1004) else (if c = 0 then 915 else 108)

theorem star_class (a b c : 𝔽) :
    Congruent (form (label a b c)) (J * (1 + transfer (1+c) (star a b c))) := by
  rw [recipe,one_smul,← add_assoc,CharTwo.add_self_eq_zero,zero_add,unchanged]
  have chk : ∀ (a b c : 𝔽) (i j : Fin 4), op a b c i j = form (code a b c) i j := by
    intro x y z i j
    fin_cases i <;> fin_cases j <;> revert x y z <;> decide +kernel
  rw [show op a b c = form (code a b c) from Matrix.ext (chk a b c)]
  exact Local.Orbit.same_profile
    ((by decide +kernel : ∀ a b c, label a b c < 1024) a b c)
    ((by decide +kernel : ∀ a b c, code a b c < 1024) a b c)
    ((by decide +kernel : ∀ a b c, Local.Orbit.profile (label a b c) =
      Local.Orbit.profile (code a b c)) a b c)

theorem label_six (a b c : 𝔽) : label a b c = 6 ↔ a = 1 ∧ b = 1 ∧ c = 1 := by
  revert a b c
  decide +kernel

theorem swaps (a b c : 𝔽) (x : Family.EvenWords) :
    transfer (1+c) (star a b c) *ᵥ Family.cut x =
      ![x.val 0 + a * (x.val 0+x.val 1) + (x.val 5 + c*(x.val 4+x.val 5)),
        x.val 1 + a * (x.val 0+x.val 1) + (x.val 5 + c*(x.val 4+x.val 5)),
        x.val 2 + b * (x.val 2+x.val 3) + (x.val 5 + c*(x.val 4+x.val 5)),
        x.val 3 + b * (x.val 2+x.val 3) + (x.val 5 + c*(x.val 4+x.val 5))] := by
  have he : (∑ i, x.val i) = 0 := x.property
  simp [Fin.sum_univ_succ] at he
  have hm := congrArg (c * ·) he
  rw [recipe,one_smul,add_mulVec,one_mulVec]
  ext i
  fin_cases i <;> simp [Family.cut,op,dotProduct,Fin.sum_univ_succ] <;> grind

end Pairs

end TwistCompatibility.Genus2.PadicGeneral
