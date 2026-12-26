import Char2Symplectic.Independent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Filter
open Matrix Module
variable {K I J : Type} [Field K] [Fintype I] [DecidableEq I]

/-- A block of any width. Two-coordinate slopes may cross pair boundaries. -/
def tile (M : Matrix (J × I) (J × I) K) (a b : J) : Matrix I I K :=
  Matrix.of fun i j => M (a,i) (b,j)

theorem blockInduction [Fintype J] [DecidableEq J]
    (W : Submodule K (Matrix I I K))
    (M : Matrix (J × I) (J × I) K) (hm : IsUnit M)
    (a : J) (h : ∀ i j, tile M i j ∈ W)
    (step : ∀ X ∈ W, ∀ Y ∈ W, X * Y ∈ W) :
    (1 : Matrix I I K) ∈ W := by
  let T : Submodule K (Matrix (J × I) (J × I) K) :=
    { carrier := {X | ∀ i j, tile X i j ∈ W}
      zero_mem' := fun _ _ => W.zero_mem
      smul_mem' := fun c _ ht i j => W.smul_mem c (ht i j)
      add_mem' := fun hx hy i j => W.add_mem (hx i j) (hy i j) }
  have closed : ∀ X ∈ T, M * X ∈ T := by
    intro X hx i j
    have e : tile (M * X) i j = ∑ l, tile M i l * tile X l j := by
      ext u v
      simp [tile,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]
    rw [e]
    exact W.sum_mem fun l _ => step _ (h i l) _ (hx l j)
  have one := leftStable T M hm h closed
  have z : tile (1 : Matrix (J × I) (J × I) K) a a = 1 := by
    ext i j
    simp [tile,Matrix.one_apply]
  exact z ▸ (show tile (1 : Matrix (J × I) (J × I) K) a a ∈ W from one a a)

theorem slopesAll [CharP K 2] [Fintype J] [DecidableEq J]
    (W : Submodule K (Matrix I I K))
    (M : Matrix (J × I) (J × I) K) (hm : IsUnit M)
    (a : J) (u v : K) (uv : v + u = 1)
    (axis : ∀ i, tile M i i ∈ W)
    (s : ∀ i j, i ≠ j → (tile M i i + tile M j j) + (tile M i j + tile M j i) ∈ W)
    (t : ∀ i j, i ≠ j → (tile M i i + tile M j j) +
      (u • tile M i j + v • tile M j i) ∈ W)
    (closed : ∀ X ∈ W, ∀ Y ∈ W, X * Y ∈ W) :
    (1 : Matrix I I K) ∈ W := by
  apply blockInduction W M hm a _ closed
  intro i j
  by_cases e : i = j
  · subst j
    exact axis i
  have diag := W.add_mem (axis i) (axis j)
  exact isolate W u v uv _ _ ((W.add_mem_iff_right diag).mp (s i j e))
    ((W.add_mem_iff_right diag).mp (t i j e))

/-- Each logical path position is synthesized from disjoint clusters. -/
theorem clusterCopies {n d : ℕ} (M : J → Matrix (Fin n × Fin d) (Fin n × Fin d) K)
    (s : Finset J) (size : 6*n^3*d^5 < s.card) :
    ∃ j ∈ s, ∃ g : Fin (6*(n*d)*d^2) → Finset J,
      (∀ a, g a ⊆ s) ∧ (∀ a b, a ≠ b → Disjoint (g a) (g b)) ∧
      ∀ a, ∃ c : J → K, ∑ i ∈ g a, c i • M i = M j := by
  apply simultaneousCopies
  simp only [Module.finrank_matrix,Module.finrank_self,Fintype.card_prod,Fintype.card_fin]
  convert size using 1
  ring

end Char2Symplectic.Filter
