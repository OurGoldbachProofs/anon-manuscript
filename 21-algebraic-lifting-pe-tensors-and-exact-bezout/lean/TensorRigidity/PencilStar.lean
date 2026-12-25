import TensorRigidity.Pencil

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Pencil
open Matrix LinearMap Module

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
variable (J : Type*) [Fintype J] [DecidableEq J]

/-- A word with just one centre and every other position the same leaf. -/
def edge (i : I) (j l : Option J) : Option I := if l = j then none else some i

def coefficient (L : I → K) (w : Option J → Option I) : K :=
  ∑ i, ∑ j, if w = edge J i j then L i else 0

def star (L : I → K) : Matrix (Option I) (J → Option I) K :=
  Matrix.of fun a t => coefficient J L (fun l => l.elim a t)

theorem symmetric (L : I → K) (w : Option J → Option I) (σ : Equiv.Perm (Option J)) :
    coefficient J L (w ∘ σ) = coefficient J L w := by
  apply Fintype.sum_congr
  intro i
  apply Fintype.sum_equiv σ
  intro j
  have h : w ∘ σ = edge J i j ↔ w = edge J i (σ j) := by
    rw [show edge J i j = edge J i (σ j) ∘ σ by
      funext l
      simp [edge, σ.injective.eq_iff]]
    constructor
    · intro he
      funext l
      obtain ⟨l,rfl⟩ := σ.surjective l
      exact congrFun he l
    · rintro rfl
      rfl
  simp [h]

theorem star_move (L M : I → K) : Movable (star J L) (star J M) := by
  intro j t a
  refine ⟨Function.update t j a, ?_⟩
  intro k
  have h : (fun l : Option J => l.elim k (Function.update t j a)) ∘
      Equiv.swap none (some j) = (fun l : Option J => l.elim a (Function.update t j k)) := by
    funext l
    cases l with
    | none => simp
    | some i =>
      by_cases h : i = j
      · subst i
        simp
      simp [Equiv.swap_apply_def, h]
  constructor <;> unfold star <;> simp only [Matrix.of_apply, ← h, symmetric]

theorem edge_value [Nontrivial J] (L : I → K) (i : I) (j : Option J) :
    coefficient J L (edge J i j) = L i := by
  have h {i' : I} {j' : Option J} : edge J i j = edge J i' j' ↔ i' = i ∧ j' = j := by
    constructor
    · intro hh
      have hj : j' = j := by
        by_contra h'
        have e := congrFun hh j'
        simp [edge, h'] at e
      subst j'
      obtain ⟨l, hl⟩ := exists_ne j
      have e := congrFun hh l
      simp [edge, hl] at e
      exact ⟨e.symm, rfl⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  simp [coefficient, h, ite_and]

theorem star_value (L : I → K) (w : Option J → Option I) :
    star J L (w none) (w ∘ some) = coefficient J L w := by
  unfold star
  rw [Matrix.of_apply]
  congr
  funext l
  cases l <;> rfl

open MvPolynomial

theorem star_diagonal (L : I → K) (hd : (Fintype.card (Option J) : K) = 0) :
    FormalZero (star J L) := by
  unfold FormalZero
  simp only [star_value, coefficient, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_comm]
  have h (j : Option J) :
      ∑ w : Option J → Option I, (∏ l, X (w l)) *
        C (if w = edge J i j then L i else 0) =
      ((X none * X (some i) ^ Fintype.card J) * C (L i)) := by
    rw [Fintype.sum_eq_single (edge J i j) (by intro w hw; simp [hw]), ite_eq_left rfl]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have h' : ∏ l ∈ Finset.univ.erase j, (X (edge J i j l) : MvPolynomial (Option I) K) =
        X (some i) ^ Fintype.card J := by
      calc
        _ = ∏ _ ∈ Finset.univ.erase j, X (some i) := Finset.prod_congr rfl
          (fun l hl => by simp [edge, (Finset.mem_erase.mp hl).1])
        _ = _ := by simp [Finset.card_erase_of_mem]
    rw [h']
    simp [edge]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show (Fintype.card (Option J) : MvPolynomial (Option I) K) = 0 by
      simpa using congrArg (C (σ := Option I)) hd, zero_mul]

theorem star_linear (L M : I → K) (z w : K) :
    star J (fun i => z * L i + w * M i) = z • star J L + w • star J M := by
  ext
  simp only [star, Matrix.of_apply, coefficient, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro i
  apply Fintype.sum_congr
  intro j
  split <;> simp

theorem star_map {F : Type*} [Field F] (L : I → K) (f : K →+* F) :
    (star J L).map f = star J (f ∘ L) := by
  ext
  simp [star, coefficient, apply_ite f]

end TensorRigidity.Pencil
