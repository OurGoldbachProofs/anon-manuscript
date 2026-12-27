import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbOddMap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Tower
open Polynomial Multi
variable {K : Type*} [Field K] [CharZero K] {T R x y z : K}

omit [CharZero K] in
theorem finiteExtra (a : Good 0 x) (g : R=0 → Good T x)
    (e : T*(x*y*z+1)+x+y+z-3=0) (d : R*(x*y*z+1)=0)
    (b : Branch y ∨ T*x*z+1=0) (c : Branch z ∨ T*x*y+1=0) : False := by
  rcases b with b|b <;> rcases c with c|c
  · have h := ((a.2.2.2 y b).2 z c).1
    exact (((g ((mul_eq_zero.mp d).resolve_right h)).2.2.2 y b).2 z c).2 e
  · have v : T+x+y-3=0 := by linear_combination e-z*c
    apply (a.2.2.2 y b).1
    linear_combination x*y*v-c
  · have v : T+x+z-3=0 := by linear_combination e-y*b
    apply (a.2.2.2 z c).1
    linear_combination x*z*v-b
  have j : y=z := by linear_combination y*b-z*c
  subst z
  have nr : R=0 := by
    apply (mul_eq_zero.mp d).resolve_right
    intro h
    have v : 2*y+x-3=0 := by linear_combination e-T*h
    exact a.2.1 (by linear_combination 4*h+x*(x-3-2*y)*v)
  apply (g nr).2.2.1
  linear_combination T*x*(e-y*b)-c

omit [CharZero K] in
theorem singleExtra (a : Good 0 x) (e : T*x*z+1=0) (h : T+x+z-3=0)
    (b : Branch z ∨ T*x=0) : False := by
  have k := b.resolve_right fun v => one_ne_zero (by linear_combination e-z*v : (1:K)=0)
  apply (a.2.2.2 z k).1
  linear_combination x*z*h-e

omit [CharZero K] in
theorem affineExtra (a : Good 0 x) (g : R=0 → Good T x)
    (y z : Option K) (e : eqn T 1 (some x) y z=0) (d : R*Multi.weight (some x) y z=0)
    (b : station T 1 y (some x) z) (c : station T 1 z (some x) y) : False := by
  cases y <;> cases z <;> simp [eqn,station,Multi.weight,s,t,-mul_eq_zero] at e d b c
  · exact singleExtra a (by linear_combination e) (by linear_combination b) c
  · exact singleExtra a (by linear_combination e) (by linear_combination c) b
  exact finiteExtra a g (by linear_combination e) d b c

omit [CharZero K] in
theorem poleExtra (a : Good 0 x) (y z : Option K) (e : eqn 1 0 (some x) y z=0)
    (b : station 1 0 y (some x) z) (c : station 1 0 z (some x) y) : False := by
  cases y <;> cases z <;> simp [eqn,station,Multi.weight,s,t,-mul_eq_zero] at e b c
  · exact a.1 e
  · rename_i y z
    have h := b.resolve_right fun h => one_ne_zero (by linear_combination e-y*h : (1:K)=0)
    have j := c.resolve_right fun j => one_ne_zero (by linear_combination e-z*j : (1:K)=0)
    exact ((a.2.2.2 y h).2 z j).1 e

variable {ℓ : ℕ} [Fact ℓ.Prime] (D : Family.Data ℓ) (L : List ℕ)

def drop (u x y z : Option K) : Prop := critical D L u x y z ∨
  ∃ b : K, x=some b ∧ extra D L b ∧ match u with
    | none => station 1 0 y x z ∧ station 1 0 z x y
    | some r => station ((scale D L:K)*aeval r (P D L)) 1 y x z ∧
      station ((scale D L:K)*aeval r (P D L)) 1 z x y ∧
      (scale D L:K)*aeval r (derivative (P D L))*Multi.weight x y z=0

theorem smooth (u x y z : Option K) (e : member D L u x y z) : ¬drop D L u x y z := by
  rintro (h|⟨b,rfl,h,v⟩)
  · exact Multi.smooth D L u x y z e h
  have a := good D L (T:=0) h (.inl rfl)
  cases u with
  | none => exact poleExtra a y z e v.1 v.2
  | some r =>
    simp only [member] at e
    have n : (scale D L:K) ≠ 0 := by exact_mod_cast scale_ne D L
    exact affineExtra a (fun q => good D L h (.inr ⟨r,(mul_eq_zero.mp q).resolve_left n,rfl⟩))
      y z e v.2.2 v.1 v.2.1
end Tower
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
