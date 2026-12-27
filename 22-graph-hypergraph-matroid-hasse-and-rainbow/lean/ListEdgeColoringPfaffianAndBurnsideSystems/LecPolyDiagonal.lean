import Mathlib.Algebra.MvPolynomial.Funext
import ListEdgeColoringPfaffianAndBurnsideSystems.LecPolySpecialization

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Poly

variable {V R : Type} [DecidableEq V] [CommSemiring R]

def merge (i j : V) (k : V) : V := if k = i then j else k

/-- Formal diagonal vanishing works over finite fields too, where mere
pointwise vanishing on the ground field would not suffice. -/
def Avoids (G : V → V → Prop) (s : Finset V) (P : MvPolynomial V R) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, G i j → MvPolynomial.rename (merge i j) P = 0

variable {G : V → V → Prop} {s t : Finset V} {P : MvPolynomial V R}

theorem Avoids.component (h : Avoids G s P) (k : ℕ) :
    Avoids G s (MvPolynomial.homogeneousComponent k P) := by
  intro i hi j hj hij
  rw [MvPolynomial.rename_homogeneousComponent, h i hi j hj hij, map_zero]

theorem freeze_merge_inside {i j : V} (hi : i ∈ t) (hj : j ∈ t) (Q : MvPolynomial V R) :
    freeze t (MvPolynomial.rename (merge i j) Q) = freeze t Q := by
  have h : (shade (R := R) t) ∘ merge i j = shade t := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [merge, shade, hi, hj]
    simp [merge, hk]
  rw [freeze, MvPolynomial.bind₁_rename, h]
  rfl

theorem freeze_merge_outside {i j : V} (hi : i ∉ t) (hj : j ∉ t) (Q : MvPolynomial V R) :
    MvPolynomial.rename (merge i j) (freeze t Q) =
      freeze t (MvPolynomial.rename (merge i j) Q) := by
  have h : (fun k => MvPolynomial.rename (merge i j) (shade (R := R) t k)) =
      shade t ∘ merge i j := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [merge, shade, hi, hj]
    by_cases hm : k ∈ t <;> simp [merge, shade, hk, hm]
  unfold freeze
  rw [MvPolynomial.bind₁_rename, MvPolynomial.rename_bind₁, h]

theorem Avoids.independent (h : Avoids G s P) (ht : t ⊆ s) (hp : freeze t P ≠ 0) :
    Independent G t := by
  intro i hi j hj hij
  apply hp
  rw [← freeze_merge_inside hi hj P, h i (ht hi) j (ht hj) hij, freeze, map_zero]

theorem Avoids.rest (h : Avoids G s P) (t : Finset V) :
    Avoids G (s \ t) (freeze t P) := by
  intro i hi j hj hij
  obtain ⟨hi, hni⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨hj, hnj⟩ := Finset.mem_sdiff.mp hj
  rw [freeze_merge_outside hni hnj, h i hi j hj hij, freeze, map_zero]

theorem avoids_of_eval {K : Type} [CommRing K] [IsDomain K] [Infinite K]
    {Q : MvPolynomial V K}
    (hz : ∀ (x : V → K) (i j : V), G i j → x i = x j → MvPolynomial.eval x Q = 0)
    (s : Finset V) : Avoids G s Q := by
  intro i _ j _ hij
  apply MvPolynomial.funext
  intro x
  rw [MvPolynomial.eval_rename, map_zero]
  apply hz _ i j hij
  by_cases h : j = i <;> simp [merge, h]

end Lec.Poly
