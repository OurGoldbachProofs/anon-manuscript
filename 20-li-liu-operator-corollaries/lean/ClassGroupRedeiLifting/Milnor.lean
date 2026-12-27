import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ClassGroupRedeiLifting

namespace Milnor
open Finset
abbrev F := ZMod 2
variable {G I E : Type} [Group G]

/-- Two binary characters for every dihedral quotient. Additional abelian
coordinates can be included in the common projection. -/
structure Coordinates (π : G → I → F) (γ : G → E → F) (p q : E → I) : Prop where
  proj : ∀ a b, π (a*b) = π a + π b
  onto : Function.Surjective π
  law : ∀ a b e, γ (a*b) e = γ a e + γ b e + π a (p e) * π b (q e)

variable {π : G → I → F} {γ : G → E → F} {p q : E → I}

theorem square (H : Coordinates π γ p q) (u : I → F) :
    ∃ c, ∀ a, π (a*c) = π a ∧ ∀ e,
      γ (a*c) e = γ a e + u (p e) * u (q e) := by
  obtain ⟨x,hx⟩ := H.onto u
  refine ⟨x*x, fun a => ⟨?_,fun e => ?_⟩⟩
  · rw [H.proj,H.proj,hx]
    funext i; simp [CharTwo.add_self_eq_zero]
  rw [H.law,H.law,H.proj,hx]
  simp [CharTwo.add_self_eq_zero]

/-- Polarization isolates the unordered edge and leaves diagonal entries alone. -/
theorem polarize (H : Coordinates π γ p q) (u v : I → F) :
    ∃ c, ∀ a, π (a*c) = π a ∧ ∀ e, γ (a*c) e = γ a e +
      (u (p e) * v (q e) + v (p e) * u (q e)) := by
  obtain ⟨b,hb⟩ := square H u
  obtain ⟨c,hc⟩ := square H v
  obtain ⟨d,hd⟩ := square H (u+v)
  refine ⟨b*c*d,fun a => ?_⟩
  rw [← mul_assoc,← mul_assoc]
  refine ⟨by rw [(hd _).1,(hc _).1,(hb _).1],fun e => ?_⟩
  rw [(hd _).2,(hc _).2,(hb _).2,Pi.add_apply,Pi.add_apply,add_mul,mul_add,mul_add]
  have twice (x : F) : x+x = 0 := CharTwo.add_self_eq_zero _
  have eq := twice (u (p e) * u (q e) + v (p e) * v (q e))
  linear_combination eq

theorem switches [DecidableEq E] [LinearOrder I] (H : Coordinates π γ p q)
    (order : ∀ e, p e ≤ q e)
    (unique : ∀ i j, p i = p j → q i = q j → i = j)
    (e : E) : ∃ c, ∀ a, π (a*c) = π a ∧ ∀ j,
      γ (a*c) j = if j = e then γ a j + 1 else γ a j := by
  classical
  let u : I → F := fun i => if i = p e then 1 else 0
  let v : I → F := fun i => if i = q e then 1 else 0
  by_cases b : p e = q e
  · obtain ⟨c,h⟩ := square H u
    refine ⟨c,fun a => ⟨(h a).1,fun j => ?_⟩⟩
    rw [(h a).2]
    by_cases f : j = e
    · subst j; simp [u,b]
    have h' : p j = p e → q j ≠ p e := fun l r => f (unique j e l (r.trans b))
    by_cases g : p j = p e
    · simp [u,f,h' g]
    simp [u,f,g]
  obtain ⟨c,h⟩ := polarize H u v
  refine ⟨c,fun a => ⟨(h a).1,fun j => ?_⟩⟩
  rw [(h a).2]
  by_cases f : j = e
  · subst j; simp [u,v,b,Ne.symm b]
  have rev : p j = q e → q j ≠ p e := by
    intro l r
    have z := order j
    rw [l,r] at z
    exact b (le_antisymm (order e) z)
  have forward : p j = p e → q j ≠ q e := fun l r => f (unique j e l r)
  have zero : u (p j)*v (q j) = 0 := by
    by_cases l : p j = p e
    · simp [v,forward l]
    simp [u,l]
  have zero' : v (p j)*u (q j) = 0 := by
    by_cases l : p j = q e
    · simp [u,rev l]
    simp [v,l]
  simp [zero,zero',f]

theorem prescribe [Fintype E] [LinearOrder I] (H : Coordinates π γ p q)
    (order : ∀ e, p e ≤ q e)
    (unique : ∀ i j, p i = p j → q i = q j → i = j)
    (x : I → F) (y : E → F) : ∃ g, π g = x ∧ γ g = y := by
  classical
  suffices ∀ S : Finset E, ∃ g, π g = x ∧ ∀ j ∈ S, γ g j = y j by
    obtain ⟨g,h,e⟩ := this univ
    exact ⟨g,h,funext fun i => e i (mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨a,ha⟩ := H.onto x
    exact ⟨a,ha,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨a,ha,d⟩ := ih
    by_cases b : γ a i = y i
    · exact ⟨a,ha,by simpa using And.intro b d⟩
    obtain ⟨c,h⟩ := switches H order unique i
    refine ⟨a*c,(h a).1.trans ha, fun j hj => ?_⟩
    rw [(h a).2]
    rcases mem_insert.mp hj with e|e
    · subst j
      simp only [↓reduceIte]
      exact (show ∀ t s : F, t ≠ s → t+1 = s by decide) _ _ b
    rw [ite_eq_right (show j ≠ i from fun eq => hi (eq ▸ e))]
    exact d _ e

end Milnor

end ClassGroupRedeiLifting
