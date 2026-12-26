import SelmerDescent.Weil
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Semidihedral

abbrev Point := ZMod 8 × Bool

def act (e : Bool) : ZMod 8 := if e then 3 else 1

def compose (x y : Point) : Point :=
  (x.1 + act x.2 * y.1, xor x.2 y.2)

def inverse (x : Point) : Point := (-act x.2 * x.1,x.2)
def idPt : Point := (0,false)
def rot : Point := (1,false)
def refl : Point := (0,true)

lemma square (e : Bool) : act e * act e = 1 := by decide +revert

lemma action (e f : Bool) : act (xor e f) = act e * act f := by decide +revert

lemma assoc (x y z : Point) :
    compose (compose x y) z = compose x (compose y z) := by
  simp only [compose,action,add_assoc,mul_add,mul_assoc,Bool.xor_assoc]

lemma left_id (x : Point) : compose idPt x = x := by
  simp [compose,idPt,act]

lemma right_id (x : Point) : compose x idPt = x := by
  simp [compose,idPt]

lemma left_inv (x : Point) : compose (inverse x) x = idPt := by
  simp [inverse,compose,idPt]

lemma right_inv (x : Point) : compose x (inverse x) = idPt := by
  simp [inverse,compose,idPt,← mul_assoc,square]

lemma conjugation : compose refl (compose rot refl) = compose rot (compose rot rot) := by
  decide

lemma central (x : Point) : (compose x rot = compose rot x ∧
    compose x refl = compose refl x) ↔ x = idPt ∨ x = (4,false) := by
  rcases x with ⟨a,e⟩
  decide +revert

def first (x : Point) : Prop :=
  x = (1,false) ∨ x = (2,false) ∨ x = (3,false) ∨ x = (1,true) ∨ x = (3,true)
instance (x : Point) : Decidable (first x) := by unfold first; infer_instance

theorem pairs (x : Point) : inverse x ≠ x ↔ first x ∨ first (inverse x) := by
  rcases x with ⟨a,e⟩
  decide +revert

theorem disjoint (x : Point) : first x → ¬first (inverse x) := by
  rcases x with ⟨a,e⟩
  decide +revert

end SelmerDescent.Semidihedral
