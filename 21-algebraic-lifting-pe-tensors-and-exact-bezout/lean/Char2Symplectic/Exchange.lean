import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Exchange
open Matrix

variable {F : Type} [Field F]

def star (x y z w : F) : Matrix (Fin 3) (Fin 3) F := diagonal ![y-x,z-x,w-x]

theorem starTest (x y z w : F) :
    (star x y z w).det ≠ 0 ↔ y ≠ x ∧ z ≠ x ∧ w ≠ x := by
  simp [star,det_diagonal,Fin.prod_univ_succ,sub_ne_zero]

def dirs (F : Type) [Field F] : Fin 4 → Matrix (Fin 3) (Fin 3) F :=
  ![-1,diagonal ![1,0,0],diagonal ![0,1,0],diagonal ![0,0,1]]

theorem starLinear (x y z w : F) :
    star x y z w = x • dirs F 0 + y • dirs F 1 + z • dirs F 2 + w • dirs F 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [star,dirs] <;> ring

theorem rankThree (F : Type) [Field F] :
    (dirs F 0).rank = 3 ∧ ∀ i, (dirs F i)ᵀ = dirs F i ∧ (dirs F i).rank ≤ 3 := by
  constructor
  · rw [rank_of_det_ne_zero (by simp [dirs,det_neg]),Fintype.card_fin]
  · intro i
    exact ⟨by fin_cases i <;> simp [dirs],rank_le_height _⟩

/-- The central symbol changes along an edge of its own encoding. Whichever
other bit changes, at least one of the three leaves retains its old value. -/
theorem noExchange {a b : F} (h : a ≠ b) :
    (star a b b b).det ≠ 0 ∧ (star b a a a).det ≠ 0 ∧
    ∀ y z w, (y = b ∨ z = b ∨ w = b) → (star b y z w).det = 0 := by
  refine ⟨(starTest ..).mpr ⟨h.symm,h.symm,h.symm⟩,
    (starTest ..).mpr ⟨h,h,h⟩,fun y z w e => ?_⟩
  by_contra hn
  obtain ⟨hy,hz,hw⟩ := (starTest ..).mp hn
  exact e.elim hy (fun hh => hh.elim hz hw)

abbrev Word := Fin 4 → Fin 2 → Bool

def flip (u : Word) (i j : Fin 4 × Fin 2) : Word :=
  fun r s => if (r,s) = i ∨ (r,s) = j then !(u r s) else u r s

def ExchangeLaw (P : Word → Prop) : Prop :=
  ∀ u v, P u → P v → ∀ i : Fin 4 × Fin 2, u i.1 i.2 ≠ v i.1 i.2 →
    ∃ j : Fin 4 × Fin 2, u j.1 j.2 ≠ v j.1 j.2 ∧ P (flip u i j)

def good (e : Fin 4 → ((Fin 2 → Bool) ≃ F)) (u : Word) :=
  (star (e 0 (u 0)) (e 1 (u 1)) (e 2 (u 2)) (e 3 (u 3))).det ≠ 0

theorem anyEncoding (e : Fin 4 → ((Fin 2 → Bool) ≃ F)) : ¬ExchangeLaw (good e) := by
  let a := e 0 ![false,false]
  let b := e 0 ![true,false]
  have h : a ≠ b := fun he => Bool.false_ne_true (congrFun ((e 0).injective he) 0)
  let u : Word := fun i => if i = 0 then ![false,false] else (e i).symm b
  let v : Word := fun i => if i = 0 then ![true,false] else (e i).symm a
  obtain ⟨hu,hv,hf⟩ := noExchange h
  intro hex
  have pu : good e u := by simpa [good,u,a] using hu
  have pv : good e v := by simpa [good,v,b] using hv
  obtain ⟨⟨i,j⟩,hd,hg⟩ := hex u v pu pv (0,0) (by exact Bool.false_ne_true)
  have hz : (i,j) ≠ ((0,1) : Fin 4 × Fin 2) := by
    rintro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact hd rfl
  have he : e 0 (flip u (0,0) (i,j) 0) = b := by
    apply congrArg (e 0)
    funext t
    fin_cases t
    · simp [flip,u]
    · change flip u (0,0) (i,j) 0 1 = false
      unfold flip
      rw [ite_eq_right (show ¬ ((0,1) = ((0,0) : Fin 4 × Fin 2) ∨ (0,1) = (i,j)) from by simp [hz.symm])]
      rfl
  unfold good at hg
  rw [he] at hg
  apply hg
  apply hf
  by_cases h1 : i = 1
  · right; left
    rw [show flip u (0,0) (i,j) 2 = (e 2).symm b by funext t; simp [flip,h1,u]]
    exact (e 2).apply_symm_apply b
  left
  rw [show flip u (0,0) (i,j) 1 = (e 1).symm b by funext t; simp [flip,Ne.symm h1,u]]
  exact (e 1).apply_symm_apply b

end Char2Symplectic.Exchange
