import AllGenusCasselsTate.Alternating

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusCasselsTate

open Finset
namespace Central

variable {U : Type} [AddCommGroup U] [Module F U]

def law (B : LinearMap.BilinForm F U) (x y : U × F) : U × F :=
  (x.1 + y.1, x.2 + y.2 + B x.1 y.1)

lemma associative (B : LinearMap.BilinForm F U) (x y z : U × F) :
    law B (law B x y) z = law B x (law B y z) := by
  simp only [law,map_add,LinearMap.add_apply]
  exact Prod.ext (add_assoc _ _ _) (by dsimp;abel)

lemma square (B : LinearMap.BilinForm F U) (x : U × F) :
    law B x x = (0,B x.1 x.1) := by
  have e (u : U) : u+u = 0 := by
    simpa only [add_smul,one_smul,zero_smul] using
      congrArg (fun a : F => a • u) (CharTwo.add_self_eq_zero (1:F))
  simp [law,e,CharTwo.add_self_eq_zero]

theorem not_split (B : LinearMap.BilinForm F U) (x : U) (hx : B x x = 1) :
    ¬ ∃ q : U → F, ∀ a b, q (a+b) = q a + q b + B a b := by
  rintro ⟨q,h⟩
  have z := h 0 0
  rw [zero_add,map_zero,add_zero,CharTwo.add_self_eq_zero] at z
  have a := h x x
  have b := congrArg Prod.fst (square B (x,0))
  change x+x = 0 at b
  rw [b,z,hx,CharTwo.add_self_eq_zero,zero_add] at a
  exact zero_ne_one a

variable {n : ℕ}
abbrev Input (n : ℕ) := Fin n → F

def upper (B : LinearMap.BilinForm F (Input n)) (x y : Input n) : F :=
  ∑ i, ∑ j, if i < j then B (Pi.single i (x i)) (Pi.single j (y j)) else 0

lemma rebuilt (x : Input n) : (∑ i, Pi.single i (x i) : Input n) = x := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem refine_zero (B : LinearMap.BilinForm F (Input n)) (alt : Alt B)
    (x y : Input n) : upper B x y + upper B y x = B x y := by
  unfold upper
  rw [sum_comm (f := fun i j => if i < j then B (Pi.single i (y i)) (Pi.single j (x j)) else 0),
    ← sum_add_distrib]
  have h : (∑ i, ∑ j, B (Pi.single i (x i)) (Pi.single j (y j))) = B x y := by
    simp_rw [← map_sum,rebuilt]
    rw [← LinearMap.sum_apply,← map_sum,rebuilt]
  rw [← h]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with hi|hi|hi
  · simp [hi,hi.not_gt]
  · subst j
    have e (a b : F) : B (Pi.single i a) (Pi.single i b) = 0 := by
      have binary : ∀ z : F, z = 0 ∨ z = 1 := by decide
      rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;>
        simp [alt (Pi.single i 1)]
    simp [e]
  · simp only [hi,hi.not_gt,↓reduceIte,zero_add]
    exact symmetry B alt _ _

theorem refinement (B : LinearMap.BilinForm F (Input n)) (alt : Alt B) :
    ∃ q : Input n → F, ∀ x y, q (x+y) = q x + q y + B x y := by
  refine ⟨fun x => upper B x x,fun x y => ?_⟩
  rw [← refine_zero B alt x y]
  unfold upper
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · simp only [Pi.add_apply, Pi.single_add, map_add,LinearMap.add_apply]
    abel
  simp

variable {G : Type} [Group G]

/-- The last condition says that the old tag detects all quadratic characters
of the finite quotient. No condition on its nonabelian characters is required. -/
structure Data (B : LinearMap.BilinForm F U) (π : G → U) (γ : G → F) : Prop where
  projection : ∀ a b, π (a*b) = π a + π b
  onto : Function.Surjective π
  primitive : ∀ a b, γ (a*b) = γ a + γ b + B (π a) (π b)
  characters : ∀ h : G → F, (∀ a b, h (a*b) = h a + h b) →
    ∀ a b, π a = π b → h a = h b

theorem constant {B : LinearMap.BilinForm F (Input n)} {π : G → Input n} {γ : G → F}
    (d : Data B π γ) (alt : Alt B) (a b : G) (h : π a = π b) : γ a = γ b := by
  obtain ⟨q,hq⟩ := refinement B alt
  have e := d.characters (fun s => γ s + q (π s)) (by
    intro u v
    rw [d.primitive,d.projection,hq]
    have z := CharTwo.add_self_eq_zero (B (π u) (π v))
    linear_combination z) a b h
  rw [h] at e
  exact add_right_cancel e

theorem switch {B : LinearMap.BilinForm F U} {π : G → U} {γ : G → F}
    (d : Data B π γ) (x : U) (hx : B x x ≠ 0) :
    ∃ c, π c = 0 ∧ ∀ a, π (a*c) = π a ∧ γ (a*c) = γ a + 1 := by
  obtain ⟨s,rfl⟩ := d.onto x
  have e : B (π s) (π s) = 1 := ((by decide : ∀ z : F, z = 0 ∨ z = 1) _).resolve_left hx
  have b := congrArg Prod.fst (square B (π s,γ s))
  have z : π (s*s) = 0 := (d.projection s s).trans b
  exact ⟨s*s,z,fun a => by
    rw [d.projection a,d.primitive a,z,d.primitive s,e,CharTwo.add_self_eq_zero]
    simp⟩

variable [Fintype G] [DecidableEq U]
def fiber (π : G → U) (γ : G → F) (u : U) (z : F) :=
  univ.filter fun a => π a = u ∧ γ a = z

theorem balance {B : LinearMap.BilinForm F U} {π : G → U} {γ : G → F}
    (d : Data B π γ) (x : U) (hx : B x x ≠ 0) (u : U) (z : F) :
    (fiber π γ u z).card * 2 = (univ.filter fun a => π a = u).card := by
  classical
  obtain ⟨c,_,hc⟩ := switch d x hx
  let A := univ.filter fun a => π a = u
  have e : (A.filter fun a => γ a = z).card = (A.filter fun a => ¬ γ a = z).card := by
    refine card_bij' (fun a _ => a*c) (fun a _ => a*c⁻¹) ?_ ?_
      (fun a _ => mul_inv_cancel_right _ _) (fun a _ => inv_mul_cancel_right _ _)
    · intro a ha
      simp only [A,mem_filter,mem_univ,true_and] at *
      simp [(hc a).1,(hc a).2,ha]
    · intro a ha
      have e := hc (a*c⁻¹)
      rw [inv_mul_cancel_right] at e
      simp only [A,mem_filter,mem_univ,true_and] at ha ⊢
      refine ⟨e.1.symm.trans ha.1,?_⟩
      have b : ∀ i j k : F, i = j + 1 → i ≠ k → j = k := by decide
      exact b _ _ _ e.2 ha.2
  have H := card_filter_add_card_filter_not (s := A) (fun a => γ a = z)
  rw [← e,← Nat.mul_two] at H
  simpa only [A,filter_filter,fiber] using H

end Central

end AllGenusCasselsTate
