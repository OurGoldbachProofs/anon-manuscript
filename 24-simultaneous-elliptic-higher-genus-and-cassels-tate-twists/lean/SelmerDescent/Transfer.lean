import SelmerDescent.Cocycle
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Transfer
open Finset LinearMap
local notation "k" => ZMod 2

/-- The two bits of the odd unit 1+2u. -/
def sgn (u : ℤ) : k := u
def bit (u : ℤ) : k := ↑(u*(u+1)/2 : ℤ)

lemma half (x : ℤ) : x*(x+1)/2 * 2 = x*(x+1) := by
  have e : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have t := Int.mul_emod x (x+1) 2
  rw [Int.add_emod] at t
  rcases e with h|h <;> rw [h] at t <;> norm_num at t <;> omega

lemma polar (x y : ℤ) : bit (x+y) = bit x + bit y + sgn x * sgn y := by
  have h : (x+y)*(x+y+1)/2 = x*(x+1)/2 + y*(y+1)/2 + x*y := by
    apply mul_right_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    conv_rhs => rw [add_mul,add_mul]
    rw [half,half,half]
    ring
  simp only [bit,sgn,h,Int.cast_add,Int.cast_mul]

variable {I J : Type} (P : Finset I) (Q : Finset J) (u : I → ℤ) (v : J → ℤ)

lemma even_sum {T : Type} (S : Finset T) (h : Even S.card) (x : k) :
    ∑ _i ∈ S, x = 0 := by
  obtain ⟨m,e⟩ := h
  rw [sum_const,e,add_smul,CharTwo.add_self_eq_zero]

lemma rectangle (p : Even P.card) (q : Even Q.card)
    (r : I → k) (s : J → k) (f : I → k) (g : J → k) :
    (∑ i ∈ P, ∑ j ∈ Q, (r i + s j + f i * g j)) =
      (∑ i ∈ P, f i) * (∑ j ∈ Q, g j) := by
  simp_rw [sum_add_distrib,even_sum Q q,even_sum P p,← mul_sum,← sum_mul,zero_add]

lemma first (p : Even P.card) (q : Even Q.card) (t : ℤ) :
    (∑ i ∈ P, ∑ j ∈ Q, sgn (t + u i + v j)) = 0 := by
  simpa [sgn] using rectangle P Q p q (fun i => sgn (t+u i)) (fun j => sgn (v j))
    (fun _ => 0) (fun _ => 0)

lemma second (p : Even P.card) (q : Even Q.card) (t : ℤ) :
    (∑ i ∈ P, ∑ j ∈ Q, bit (t + u i + v j)) =
    (∑ i ∈ P, sgn (u i)) * (∑ j ∈ Q, sgn (v j)) := by
  rw [← rectangle P Q p q (fun i => bit (t + u i))
    (fun j => bit (v j) + sgn t * sgn (v j))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [polar,show sgn (t+u i) = sgn t + sgn (u i) by simp [sgn]]
  ring

variable {V : Type} [AddCommGroup V] [Module k V]
  (B : LinearMap.BilinForm k V) (L : Submodule k (V × V × V))
  (iso : ∀ x ∈ L, ∀ y ∈ L,
    B x.1 y.1 + B x.2.1 y.2.2 + B x.2.2 y.2.1 = 0)

include iso
lemma pairing {a b e x y : V} (he : (a,b,e) ∈ L) (hx : (x,y,0) ∈ L) :
    B y e = B x a := by
  have h : B x a + B y e + B 0 b = 0 := iso _ hx _ he
  rw [map_zero,LinearMap.zero_apply,add_zero] at h
  exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _) |>.symm

omit iso in
lemma correction {a b d e f : V} (he : (a,b,e) ∈ L) (ha : (a,d,0) ∈ L)
    (hf : ∀ x y : V, (x,y,0) ∈ L → B y f = 0) :
    (0,b-d,e) ∈ L ∧ B (b-d) f = B b f := by
  have h := L.sub_mem he ha
  constructor
  · simpa using h
  · rw [map_sub,LinearMap.sub_apply,hf a d ha,sub_zero]

lemma symmetric (alt : ∀ z, B z z = 0) {b d e f : V}
    (he : (0,b,e) ∈ L) (hf : (0,d,f) ∈ L) : B b f = B d e := by
  have h : B 0 0 + B b f + B e d = 0 := iso _ he _ hf
  rw [alt,zero_add,Cocycle.symmetry B alt e d] at h
  exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)

end SelmerDescent.Transfer
