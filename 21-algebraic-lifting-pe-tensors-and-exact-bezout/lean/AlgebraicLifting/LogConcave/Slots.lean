import AlgebraicLifting.LogConcave.Index
import AlgebraicLifting.LogConcave.Alexandrov

/-! Coordinate identities for two varying bodies and the dimension induction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open Finset MeasureTheory MixedVolume AlgebraicLifting.Convex Filter Topology Function
open scoped Pointwise
variable {n : ℕ} {ρ : Type}


abbrev Shape (n : ℕ) := Set (Fin n → ℝ)

def slots (F : Fin n → Shape (n+2)) (P Q : Shape (n+2)) : ℝ :=
  mixedVolume (Fin.cons P (Fin.cons Q F))

def Alexandrov (n : ℕ) :=
  ∀ F : Fin n → Shape (n+2), (∀ k, Body (F k)) →
    IndexOne {P | Body P} (slots F)

variable {F : Fin n → Shape (n+2)} {P Q R : Shape (n+2)}

theorem cons_bodies {m : ℕ} {A : Fin m → Shape n} (h : ∀ i, Body (A i))
    {B : Shape n} (b : Body B) : ∀ k, Body ((Fin.cons B A : Fin (m+1) → Shape n) k) := by
  intro k
  exact Fin.cases b h k

theorem slots_pair (F : Fin n → Shape (n+2)) (P Q : Shape (n+2)) :
    slots F P Q = pair 0 (Fin.succ 0) (Fin.cons P (Fin.cons Q F)) P Q := by
  rw [slots, pair, ← Fin.cons_update, Fin.update_cons_zero, Fin.update_cons_zero]

theorem slots_symm (F : Fin n → Shape (n+2)) (P Q : Shape (n+2)) :
    slots F P Q = slots F Q P := by
  rw [slots_pair, pair_symm (Ne.symm (Fin.succ_ne_zero _)), pair,
    ← Fin.cons_update, Fin.update_cons_zero, Fin.update_cons_zero]
  rfl

theorem slots_ray (h : ∀ i, Body (F i)) (p : Body P) (q : Body Q)
    (r : Body R) {t : ℝ} (ht : 0 ≤ t) :
    slots F (P + t • R) Q = slots F P Q + t * slots F R Q := by
  have he := pair_pencil 0 (Fin.succ 0) (cons_bodies (cons_bodies h q) p) p r q ht
  simp only [pair, ← Fin.cons_update, Fin.update_cons_zero] at he
  exact he

theorem slots_repeat (P Q R : Shape (n+2)) :
    slots (fun _ => R) P Q = form 0 (Fin.succ 0) R P Q := by
  rw [slots, form, pair]
  apply congrArg (mixedVolume (ι := Fin (n+2)))
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ, update_apply, Fin.succ_inj, Fin.succ_ne_zero, ↓reduceIte]

section Permutations
variable (A : Fin n → Shape (n+3)) (X Y Z : Shape (n+3))

theorem slots_front :
    slots (Fin.cons Z A) X Y = mixedVolume (Fin.cons Z (Fin.cons X (Fin.cons Y A))) := by
  let e : Equiv.Perm (Fin (n+3)) := (Equiv.swap 0 (Fin.succ 0)).trans
    (Equiv.swap (Fin.succ 0) (Fin.succ (Fin.succ 0)))
  unfold slots
  rw [← mixed_perm (Fin.cons X (Fin.cons Y (Fin.cons Z A))) e]
  apply congrArg (mixedVolume (ι := Fin (n+3)))
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · rfl
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun l => ?_) j
  · rfl
  simp only [e, Equiv.trans_apply, Equiv.swap_apply_def, Fin.succ_inj, Fin.succ_ne_zero, ↓reduceIte, Fin.cons_succ]

theorem slots_exchange :
    slots (Fin.cons Z A) X Y = slots (Fin.cons X A) Z Y := by
  rw [slots_front, slots, ← mixed_perm (Fin.cons Z (Fin.cons X (Fin.cons Y A)))
    (Equiv.swap (Fin.succ 0) (Fin.succ (Fin.succ 0)))]
  apply congrArg (mixedVolume (ι := Fin (n+3)))
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · rw [Equiv.swap_apply_of_ne_of_ne] <;> first | rfl | exact (Fin.succ_ne_zero _).symm
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun l => ?_) j
  · rfl
  rw [Equiv.swap_apply_of_ne_of_ne] <;> first | rfl | simp only [Fin.succ_inj, ne_eq,
      Fin.succ_ne_zero, not_false_eq_true]

theorem slots_swap (U : Fin n → Shape (n+2)) (i j : Fin n) (P Q : Shape (n+2)) :
    slots (fun k => U (Equiv.swap i j k)) P Q = slots U P Q := by
  unfold slots
  rw [← mixed_perm (Fin.cons P (Fin.cons Q U)) (Equiv.swap i.succ.succ j.succ.succ)]
  apply congrArg (mixedVolume (ι := Fin (n+2)))
  funext k
  refine Fin.cases ?_ (fun a => ?_) k
  · rw [Equiv.swap_apply_of_ne_of_ne] <;> first | rfl | exact (Fin.succ_ne_zero _).symm
  refine Fin.cases ?_ (fun b => ?_) a
  · rw [Equiv.swap_apply_of_ne_of_ne] <;> first | rfl |
      exact fun e => Fin.succ_ne_zero _ (Fin.succ_injective _ e.symm)
  by_cases hi : b = i
  · simp [hi]
  by_cases hj : b = j
  · simp [hj]
  simp [Equiv.swap_apply_def, hi, hj]
end Permutations

end AlgebraicLifting.LogConcave
