import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EquivariantIwasawaTwists
namespace Examples

abbrev Plane := ZMod 3 × ZMod 3

def wedge (x y : Plane) := x.1*y.2-x.2*y.1

def i (x : Plane) : Plane := (x.2,-x.1)
def j (x : Plane) : Plane := (x.1+x.2,x.1-x.2)

theorem quaternion :
    (∀ x, i (i x) = -x ∧ j (j x) = -x ∧ i (j x) = -j (i x)) ∧
    (∀ x y, wedge (i x) (i y) = wedge x y ∧ wedge (j x) (j y) = wedge x y) ∧
    (∀ x, wedge x x = 0 ∧ (x ≠ 0 → wedge x (i x) ≠ 0)) ∧
    (∀ (x : Plane) (c : ZMod 3), i x = c • x → x = 0) := by
  decide +kernel

def entry (a b c d : ZMod 3) (x y : Plane) :=
  x.1*(a*y.1+b*y.2)+x.2*(c*y.1+d*y.2)

theorem unique_form : ∀ a b c d : ZMod 3,
    entry a b c d (i (1,0)) (i (1,0)) = a →
    entry a b c d (i (1,0)) (i (0,1)) = b →
    entry a b c d (j (1,0)) (j (1,0)) = a →
    a = 0 ∧ d = 0 ∧ c = -b := by
  decide +kernel

theorem scalar_commutant : ∀ a b c d : ZMod 3,
    (a,c) = i (b,d) → (a+b,c+d) = j (a,c) → a = d ∧ b = 0 ∧ c = 0 := by
  decide +kernel

theorem odd_allowed : (∀ a b : ZMod 3, a*b = b*a) ∧
    (∀ a : ZMod 3, (∀ b : ZMod 3, a*b = 0) → a = 0) ∧
    Odd (Module.finrank (ZMod 3) (ZMod 3)) := by
  rw [Module.finrank_self]
  exact ⟨mul_comm,fun a h => by simpa using h 1,odd_one⟩

def shear (a : ZMod 3) (x : Plane) : Plane := (x.1+a*x.2,x.2)

theorem action : (∀ x, shear 0 x = x) ∧
    (∀ a b x, shear (a+b) x = shear a (shear b x)) ∧
    (∀ a x y, wedge (shear a x) (shear a y) = wedge x y) ∧
    (∀ x, shear 1 x = x ↔ x.2 = 0) := by
  decide +kernel

/-- No equivariant section of the quotient to the second coordinate,
even among set maps. -/
theorem nonsplit : ¬ ∃ s : ZMod 3 → Plane, (∀ a, (s a).2 = a) ∧
    ∀ t a, shear t (s a) = s a := by
  rintro ⟨s,h,k⟩
  have e := (action.2.2.2 (s 1)).mp (k 1 1)
  rw [h] at e
  exact one_ne_zero e

theorem indecomposable (x : Plane) (h : x.2 ≠ 0) :
    ∀ y : Plane, ∃ a b : ZMod 3, y = a • x + b • shear 1 x := by
  revert x
  decide +kernel

abbrev Standard := ZMod 5 × ZMod 5

def cycle (x : Standard) : Standard := (-x.2,x.1-x.2)
def flip (x : Standard) : Standard := (x.2,x.1)
def dot (x y : Standard) := 2*x.1*y.1+2*x.2*y.2-x.1*y.2-x.2*y.1

theorem symmetric_group :
    (∀ x, cycle (cycle (cycle x)) = x ∧ flip (flip x) = x ∧
      flip (cycle (flip x)) = cycle (cycle x)) ∧
    (∀ x y, dot y x = dot x y ∧ dot (flip x) (flip y) = dot x y ∧
      dot (cycle x) (cycle y) = dot x y) ∧
    (∀ x, dot x x = 0 → x = 0) ∧
    (∀ (x : Standard) (c : ZMod 5), cycle x = c • x → x = 0) := by
  decide +kernel

theorem root_sign {m : ℕ} (symp : Even m) : (-1 : ℤ)^m = 1 ∧ m ≠ 1 := by
  obtain ⟨n,rfl⟩ := symp
  exact ⟨by rw [← two_mul,pow_mul]; simp,by omega⟩

end Examples
end EquivariantIwasawaTwists

namespace EquivariantIwasawaTwists.Examples
open Polynomial

theorem grid_wall (p : ℕ) [Fact p.Prime] :
    ∃ f : (ZMod p)[X], f.natDegree = p ∧ f ≠ 0 ∧ ∀ x, f.eval x = 0 := by
  have lt : (X : (ZMod p)[X]).natDegree < (X^p : (ZMod p)[X]).natDegree := by
    rw [natDegree_X,natDegree_X_pow]
    exact (Fact.out : Nat.Prime p).one_lt
  have d : (X^p-X : (ZMod p)[X]).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt lt,natDegree_X_pow]
  refine ⟨_,d,?_,?_⟩
  · intro e
    rw [e,natDegree_zero] at d
    exact (Fact.out : Nat.Prime p).ne_zero d.symm
  · intro x
    rw [eval_sub,eval_pow,eval_X,ZMod.pow_card,sub_self]

theorem residual_trace :
    (-11 : ZMod 3) = 1 ∧ (-19 : ZMod 5) = 1 ∧
    (∀ a : ZMod 3, a ≠ 0 → -a ≠ a) ∧
    (∀ a : ZMod 5, a ≠ 0 → -a ≠ a) := by
  decide +kernel

end EquivariantIwasawaTwists.Examples
