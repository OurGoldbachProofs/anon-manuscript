import AllGenusCasselsTate.Alternating

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusCasselsTate

open Matrix Finset
namespace Spanning
variable {n : ℕ}
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) F

def elementary (i j : Fin n) : Square n :=
  of fun a b => if a = i ∧ b = j then 1 else 0

theorem expand (D : Square n) :
    ∑ i, ∑ j, D i j • elementary i j = D := by
  ext a b
  simp [Matrix.sum_apply,elementary,ite_and]

theorem all_alternating (S : Submodule F (Square n))
    (edge : ∀ i j, i ≠ j → elementary i j + elementary j i ∈ S)
    (D : Square n) (sym : D.IsSymm) (diag : ∀ i, D i i = 0) : D ∈ S := by
  let T : Square n := of fun i j => if i < j then D i j else 0
  have splitD : D = T + Tᵀ := by
    ext i j
    rcases lt_trichotomy i j with h|h|h
    · simp [T,h,h.not_gt]
    · subst j
      simp [T,diag]
    · rw [Matrix.add_apply,transpose_apply]
      simp only [T,of_apply,h,h.not_gt,↓reduceIte,zero_add]
      exact sym.apply j i
  have e : D = ∑ i, ∑ j, T i j • (elementary i j + elementary j i) := by
    simp only [smul_add,sum_add_distrib]
    have t : ∑ i, ∑ j, T i j • elementary j i = Tᵀ := by
      rw [sum_comm]
      exact expand Tᵀ
    rw [t,expand,← splitD]
  rw [e]
  apply S.sum_mem
  intro i _
  apply S.sum_mem
  intro j _
  by_cases h : i = j
  · subst j
    simp [T]
  exact S.smul_mem _ (edge i j h)

variable {V : Type} [AddCommGroup V] [Module F V]
def gram (W : LinearMap.BilinForm F V) (e : Fin n → V) : Square n :=
  of fun i j => W (e i) (e j)

def axis (v : Fin n → V) (i a : Fin n) := if a = i then v i else 0

lemma polarize (W : LinearMap.BilinForm F V) (alt : Alt W) (v : Fin n → V)
    (adj : ∀ i j, i ≠ j → W (v i) (v j) = 1) (i j : Fin n) (h : i ≠ j) :
    gram W (axis v i + axis v j) = elementary i j + elementary j i := by
  ext a b
  by_cases x : a = i <;> by_cases y : a = j <;> by_cases z : b = i <;> by_cases w : b = j <;>
    simp_all [gram,axis,elementary,alt (v i),alt (v j)]

theorem star_surjective (W : LinearMap.BilinForm F V) (alt : Alt W) (v : Fin n → V)
    (adj : ∀ i j, i ≠ j → W (v i) (v j) = 1)
    (S : Submodule F (Square n))
    (reach : ∀ i j, i ≠ j → gram W (axis v i + axis v j) ∈ S)
    (D : Square n) (sym : D.IsSymm) (diag : ∀ i, D i i = 0) : D ∈ S := by
  apply all_alternating S _ D sym diag
  intro i j h
  rw [← polarize W alt v adj i j h]
  exact reach i j h

theorem affine_target (W : LinearMap.BilinForm F V) (alt : Alt W) (v : Fin n → V)
    (adj : ∀ i j, i ≠ j → W (v i) (v j) = 1)
    (S : Submodule F (Square n))
    (reach : ∀ i j, i ≠ j → gram W (axis v i + axis v j) ∈ S)
    (A D : Square n) (sa : A.IsSymm) (sd : D.IsSymm)
    (da : ∀ i, A i i = 0) (dd : ∀ i, D i i = 0) :
    ∃ B ∈ S, A + B = D := by
  refine ⟨D-A,star_surjective W alt v adj S reach _ ?_ ?_,by abel⟩
  · unfold Matrix.IsSymm
    rw [transpose_sub,sd.eq,sa.eq]
  exact fun i => by simp [dd,da]

end Spanning

end AllGenusCasselsTate
