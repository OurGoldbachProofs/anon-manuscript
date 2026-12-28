module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdt

abbrev Bit := ZMod 2

variable {I J K : Type} [Fintype I] [Field K] [CharP K 2]

def energy (M : Matrix I I K) (x : I → K) : K :=
  ∑ i, ∑ j, M i j * x i * x j

theorem diagonal (M : Matrix I I K) (h : ∀ i j, M i j = M j i) (x : I → K) :
    energy M x = ∑ i, M i i * x i ^ 2 := by
  classical
  let f := fun p : I × I => if p.1 = p.2 then (0:K) else M p.1 p.2 * x p.1 * x p.2
  have s : ∑ p, f p = 0 := by
    apply Finset.sum_involution (fun p _ => Prod.swap p)
    · rintro ⟨a,b⟩ _
      by_cases e : a = b
      · simp [f,e]
      simp only [f,Prod.swap_prod_mk,ite_eq_right e,ite_eq_right (Ne.symm e)]
      rw [h a b,mul_right_comm (M b a),CharTwo.add_self_eq_zero]
    · rintro ⟨a,b⟩ _ ne he
      have e : b = a := congrArg Prod.fst he
      exact ne (by simp [f,e])
    · intros; simp
    · intros; rfl
  rw [Fintype.sum_prod_type] at s
  rw [energy,← zero_add (∑ i, M i i * x i ^ 2),← s,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : M i i * x i ^ 2 = ∑ j, if i = j then M i j * x i * x j else 0 := by
    simp [sq,mul_assoc]
  rw [e,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases a : i = j <;> simp [f,a]

omit [CharP K 2] in
theorem duplicate_sum [CharP K 2] (x : I → K) :
    ∑ i, (x i + x i) = 0 := by simp [CharTwo.add_self_eq_zero]

def line (A : J → I → Bit) (x : I → Bit) (j : J) : Bit :=
  ∑ i, A j i * x i

def eqs (e : Bit →+* K) (M : J → Matrix I I K) (b : J → Bit)
    (U : Set I) (x : I → K) : Prop :=
  (∀ i, i ∉ U → x i = 0) ∧ ∀ j, energy (M j) x = e (b j)

theorem digit (t : Bit) : t = 0 ∨ t = 1 := by revert t; decide

theorem from_binary (e : Bit →+* K) (M : J → Matrix I I K)
    (hs : ∀ j i l, M j i l = M j l i) (A : J → I → Bit)
    (hd : ∀ j i, M j i i = e (A j i)) (x : I → Bit) (j : J) :
    energy (M j) (e ∘ x) = e (line A x j) := by
  rw [diagonal _ (hs j),line,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hd,Function.comp_apply,map_mul]
  rcases digit (x i) with h|h <;> simp [h]

theorem transfer (e : Bit →+* K) (M : J → Matrix I I K)
    (hs : ∀ j i l, M j i l = M j l i) (A : J → I → Bit)
    (hd : ∀ j i, M j i i = e (A j i)) (b : J → Bit) (U : Set I) :
    (∃ x, eqs e M b U x) ↔
    ∃ x : I → Bit, (∀ i, i ∉ U → x i = 0) ∧ line A x = b := by
  constructor
  · rintro ⟨x,hx,h⟩
    let _ : Module Bit K := Module.compHom K e
    obtain ⟨r,hr⟩ := Module.Projective.exists_dual_eq_one Bit (one_ne_zero : (1:K) ≠ 0)
    have proj (t : Bit) : r (e t) = t := by
      rcases digit t with rfl|rfl <;> simp [hr]
    refine ⟨fun i => r (x i ^ 2),fun i hi => by simp [hx i hi],?_⟩
    ext j
    have q := h j
    rw [diagonal _ (hs j)] at q
    have y := congrArg r q
    rw [map_sum, proj] at y
    refine Eq.trans ?_ y
    unfold line
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hd]
    rcases digit (A j i) with u|u <;> simp [u]
  · rintro ⟨x,h,rfl⟩
    exact ⟨e ∘ x,fun i hi => by simp [h i hi], from_binary e M hs A hd x⟩

end Qdt
