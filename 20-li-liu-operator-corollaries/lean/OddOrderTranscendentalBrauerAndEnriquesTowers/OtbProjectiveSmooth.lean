import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbStationary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Multi
variable {K : Type*} [Field K] [CharZero K]

def change : Option K → Option K → Prop
  | none, v => v=some 1
  | some T, none => T=6
  | some T, some x => (x-1)*(T-6)=24

def occurs (x : Option K) := ∃ t, Base.occurs t ∧ change t x

theorem rational {x : Option ℚ} (h : occurs x) : x=some 1 := by
  obtain ⟨t,b,c⟩ := h
  rw [Base.rational b] at c
  exact c

theorem branch {T : K} {x : Option K} (e : change (some T) x) (h : Base.Branch T) :
    ∃ u, x=some u ∧ Branch u := by
  cases x with
  | none => rcases h with rfl|rfl|rfl <;> norm_num [change] at e
  | some v =>
    refine ⟨v,rfl,?_⟩
    simp only [change] at e
    rcases h with rfl|rfl|rfl
    · right; right; right; linear_combination e/2
    · right; right; left; linear_combination e/4
    · right; left; linear_combination e/6

def s : Option K → K
  | none => 1
  | some a => a

def t : Option K → K
  | none => 0
  | some _ => 1

def weight (x y z : Option K) := s x*s y*s z+t x*t y*t z

def eqn (A B : K) (x y z : Option K) := A * weight x y z +
  B*(s x*t y*t z+t x*s y*t z+t x*t y*s z-3*t x*t y*t z)

def station (A B : K) (x y z : Option K) : Prop :=
  match x with
  | none => A*t y*t z+B*(s y*t z+t y*s z-3*t y*t z)=0
  | some u => Branch u ∨ A*s y*s z+B*t y*t z=0

def still (A B : K) (x y z : Option K) :=
  station A B x y z ∧ station A B y x z ∧ station A B z x y

theorem affine (T R : K) (v : T=0 → R ≠ 0) (g : R=0 → Safe T) (x y z : Option K)
    (e : eqn T 1 x y z=0) (d : R*weight x y z=0) (h : still T 1 x y z) : False := by
  cases x <;> cases y <;> cases z <;>
    simp [eqn,weight,s,t,still,station,-mul_eq_zero] at e d h
  · exact v e d
  · exact single (T:=T) (by linear_combination e) (by linear_combination h.1) h.2.1 h.2.2
  · exact single (T:=T) (by linear_combination e) (by linear_combination h.2.1) h.1 h.2.2
  · exact single (T:=T) (by linear_combination e) (by linear_combination h.2.2) h.1 h.2.1
  · exact finite g (by linear_combination e) d h.1 h.2.1 h.2.2

theorem infinity (x y z : Option K) (e : eqn 1 0 x y z=0) (h : still 1 0 x y z) : False := by
  cases x <;> cases y <;> cases z <;>
    simp [eqn,weight,s,t,still,station] at e h
  · exact nz h e
  · exact nz h e
  · exact nz h e
  · exact infinite e (h.1.imp_right mul_eq_zero.mpr)
      (h.2.1.imp_right mul_eq_zero.mpr) (h.2.2.imp_right mul_eq_zero.mpr)

open Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] (D : Family.Data ℓ) (L : List ℕ)

def member (u : Option K) (x y z : Option K) : Prop :=
  match u with
  | none => eqn 1 0 x y z=0
  | some r => eqn ((scale D L:K)*aeval r (P D L)) 1 x y z=0

def critical (u : Option K) (x y z : Option K) : Prop :=
  match u with
  | none => still 1 0 x y z
  | some r => still ((scale D L:K)*aeval r (P D L)) 1 x y z ∧
    (scale D L:K)*aeval r (derivative (P D L))*weight x y z=0

theorem smooth (u x y z : Option K) (e : member D L u x y z) : ¬critical D L u x y z := by
  intro h
  cases u with
  | none => exact infinity x y z e h
  | some r =>
    simp only [member,critical] at e h
    have n : (scale D L:K) ≠ 0 := by exact_mod_cast scale_ne D L
    exact affine _ _ (fun v => mul_ne_zero n (simple D L r ((mul_eq_zero.mp v).resolve_left n)))
      (fun d => regular D L r ((mul_eq_zero.mp d).resolve_left n)) x y z e h.2 h.1

end Multi

end OddOrderTranscendentalBrauerAndEnriquesTowers
