import AllGenusPrimeTwist.QuadraticPencil
import AllGenusPrimeTwist.BaseDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusPrimeTwist.Pencil
open Matrix
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

theorem ratio [CharP K 2] (J N : Matrix ι ι K) (hN : N*N = 0) (z : K) :
    (1+z) • (J * change N z) = z • (J * (1 + (1+N)*change N z)) := by
  rw [normal_coordinates N hN,shape,Matrix.mul_smul,Matrix.mul_smul,smul_comm]

/-- Even in dimension two a non-alternating intermediate graph may miss
a mixed space meeting both axes. -/
theorem diagonal_obstruction (T : Matrix ι ι K) (a b : ι) (hab : a ≠ b) (h : T a a ≠ 0) :
    (∃ x : ι → K, x ≠ 0 ∧ mixed {a} x 0) ∧ (∃ y : ι → K, y ≠ 0 ∧ mixed {a} 0 y) ∧
      ∀ x, mixed {a} x (T *ᵥ x) → x = 0 := by
  obtain ⟨hx,hy⟩ := hits_both (K := K) {a} a b rfl (by simp [Ne.symm hab])
  refine ⟨hx,hy,fun x he => ?_⟩
  have hh := he.2 a rfl
  rw [mulVec,dotProduct,Finset.sum_eq_single a] at hh
  · ext i
    by_cases hi : i = a
    · subst i; exact (mul_eq_zero.mp hh).resolve_left h
    exact he.1 i hi
  · intro i _ hi
    rw [he.1 i hi,mul_zero]
  simp

theorem obstruction_with_hits (T : Matrix ι ι K) (hs : T.IsSymm)
    (hn : T ≠ 0) (hc : 2 < Fintype.card ι) :
    ∃ S : Set ι, (∃ x : ι → K, x ≠ 0 ∧ mixed S x 0) ∧
    (∃ y : ι → K, y ≠ 0 ∧ mixed S 0 y) ∧ ∀ x, mixed S x (T *ᵥ x) → x = 0 := by
  obtain ⟨S,⟨a,ha⟩,⟨b,hb⟩,avoid⟩ := obstruction T hs hn hc
  obtain ⟨x,y⟩ := hits_both (K := K) S a b ha hb
  exact ⟨S,x,y,avoid⟩

theorem plane (T : Matrix (Fin 2) (Fin 2) K) (hs : T.IsSymm) (alt : ∀ i, T i i = 0)
    (x : Fin 2 → K) : T *ᵥ x = T 0 1 • Graph.flipV x := by
  have e : T 1 0 = T 0 1 := hs.apply 0 1
  funext i
  fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,alt,e,Graph.flipV]

end AllGenusPrimeTwist.Pencil
