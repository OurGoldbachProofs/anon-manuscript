import TwistCompatibility.Elliptic.Mixed.Candidates
import TwistCompatibility.Elliptic.Mixed.SquareLift
import TwistCompatibility.Elliptic.DescentProof
import TwistCompatibility.Elliptic.Redei.Arithmetic

noncomputable section
namespace TwistCompatibility.Elliptic.Mixed.Gaussian
open Module
open scoped Classical

def full : Descent.Curve := ⟨6,9,[3]⟩

theorem full_valid : Descent.valid full = true := by decide +kernel

theorem old_class (q : ℕ) (hq : q % 24 = 17) :
    q % 8 = 1 ∧ Redei.symbol q 3 = 1 ∧
    (∃ z : ℚ_[2], z^2 = q) ∧ finrank F (Descent.solutions full 0 1) = 0 := by
  have h : q % 8 = 1 := by omega
  refine ⟨h,?_,square_mod_eight h,?_⟩
  · have hc : jacobiSym (q : ℤ) 3 = jacobiSym 2 3 := jacobiSym.mod_left' (by omega)
    rw [Redei.symbol,hc]
    norm_num
  rw [← Descent.score_eq full_valid (by decide : 0 ∈ Descent.labels)
    (by decide : 1 ∈ Descent.choices full)]
  decide +kernel

def quadratic (q : ℕ) (a : ZMod q) : Prop := ∃ y : ZMod q, y^2 = a

/-- The value of the new character on the generator 1+i. -/
def character (q : ℕ) (j : ZMod q) : Dual F B :=
  if quadratic q (1+j) then 0 else (LinearMap.snd F F F).domRestrict B

theorem success (q : ℕ) (j : ZMod q) :
    pass (finrank F B) 0 0 true (character q j ≠ 0) ↔ ¬ quadratic q (1+j) := by
  have ne : (LinearMap.snd F F F).domRestrict B ≠ 0 := by
    intro he
    have h : (1:F) = 0 := DFunLike.congr_fun he ⟨(0,1),by change (0:F) = 0; rfl⟩
    exact one_ne_zero h
  rw [dimensions.1]
  by_cases h : quadratic q (1+j) <;> simp [pass,character,h,ne]

theorem seventeen :
    Nat.Prime 17 ∧ 17 % 24 = 17 ∧ (4:ZMod 17)^2 = -1 ∧
    ¬quadratic 17 (1+4) ∧ ¬quadratic 17 (1-4) ∧
    finrank F (Descent.solutions full 0 1) = 0 ∧
    pass (finrank F B) 0 0 true (character 17 4 ≠ 0) := by
  rw [success]
  refine ⟨by decide,by decide,by decide +kernel,?_,?_,(old_class 17 rfl).2.2.2,?_⟩ <;>
    unfold quadratic <;> decide +kernel

theorem forty_one :
    Nat.Prime 41 ∧ 41 % 24 = 17 ∧ (9:ZMod 41)^2 = -1 ∧
    quadratic 41 (1+9) ∧ quadratic 41 (1-9) ∧
    finrank F (Descent.solutions full 0 1) = 0 ∧
    ¬pass (finrank F B) 0 0 true (character 41 9 ≠ 0) := by
  rw [success]
  refine ⟨by decide,by decide,by decide +kernel,?_,?_,(old_class 41 rfl).2.2.2,?_⟩ <;>
    unfold quadratic <;> decide +kernel

end TwistCompatibility.Elliptic.Mixed.Gaussian
