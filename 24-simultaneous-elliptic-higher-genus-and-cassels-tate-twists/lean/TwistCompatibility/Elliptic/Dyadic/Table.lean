import TwistCompatibility.Elliptic.Dyadic.Types
import TwistCompatibility.Elliptic.Instances.OddImage

noncomputable section
namespace TwistCompatibility.Elliptic.Dyadic
open Module Submodule
open Boundary (Codes Profile F V vec imageSet localSpace units)
open TwistCompatibility.Genus2.Curves (rank rank_span)

/-- The 56 rows are in typeIndex order. The columns run through D = 1, 3, 5, 7.
Each triple lists the columns of a binary six-by-three matrix, low bit first. -/
def matrices : List Profile :=
  [[[10,18,36],[3,17,37],[10,18,38],[3,17,36]],
   [[8,18,39],[1,18,46],[8,18,37],[1,18,44]],
   [[10,18,36],[3,17,37],[10,18,38],[3,17,36]],
   [[8,18,39],[1,18,46],[8,18,37],[1,18,44]],
   [[2,8,16],[2,9,16],[2,8,16],[11,18,39]],
   [[1,2,16],[11,18,37],[1,2,16],[2,9,16]],
   [[2,8,16],[2,9,16],[2,8,16],[11,18,39]],
   [[1,2,16],[11,18,37],[1,2,16],[2,9,16]],
   [[1,18,46],[9,18,38],[10,18,38],[9,18,36]],
   [[8,18,39],[9,18,38],[3,17,37],[9,18,36]],
   [[1,18,46],[9,18,38],[10,18,38],[9,18,36]],
   [[8,18,39],[9,18,38],[3,17,37],[9,18,36]],
   [[10,18,36],[2,9,16],[8,18,37],[2,9,16]],
   [[3,17,36],[2,9,16],[1,18,44],[2,9,16]],
   [[10,18,36],[2,9,16],[8,18,37],[2,9,16]],
   [[3,17,36],[2,9,16],[1,18,44],[2,9,16]],
   [[10,18,36],[9,18,38],[1,18,44],[9,18,36]],
   [[3,17,36],[9,18,38],[8,18,37],[9,18,36]],
   [[10,18,36],[9,18,38],[1,18,44],[9,18,36]],
   [[3,17,36],[9,18,38],[8,18,37],[9,18,36]],
   [[10,18,36],[2,9,16],[8,18,37],[9,18,36]],
   [[3,17,36],[2,9,16],[1,18,44],[9,18,36]],
   [[10,18,36],[2,9,16],[8,18,37],[9,18,36]],
   [[3,17,36],[2,9,16],[1,18,44],[9,18,36]],
   [[10,18,36],[9,18,38],[1,18,44],[9,18,36]],
   [[3,17,36],[9,18,38],[8,18,37],[9,18,36]],
   [[10,18,36],[9,18,38],[1,18,44],[9,18,36]],
   [[3,17,36],[9,18,38],[8,18,37],[9,18,36]],
   [[11,23,32],[13,20,33],[7,11,34],[4,25,35]],
   [[11,21,39],[4,25,33],[5,11,48],[13,20,35]],
   [[5,11,50],[6,25,42],[11,21,37],[15,22,39]],
   [[7,11,32],[15,22,37],[11,23,34],[6,25,40]],
   [[5,9,49],[13,22,38],[7,9,33],[15,20,32]],
   [[5,9,49],[4,27,34],[7,9,33],[6,27,41]],
   [[9,23,35],[4,27,34],[9,21,38],[6,27,41]],
   [[9,23,35],[13,22,38],[9,21,38],[15,20,32]],
   [[9,21,36],[15,20,34],[5,9,51],[4,27,32]],
   [[9,21,36],[6,27,43],[5,9,51],[13,22,36]],
   [[7,9,35],[6,27,43],[9,23,33],[13,22,36]],
   [[7,9,35],[15,20,34],[9,23,33],[4,27,32]],
   [[9,21,36],[6,27,43],[9,23,33],[4,27,32]],
   [[9,21,36],[15,20,34],[9,23,33],[13,22,36]],
   [[7,9,35],[15,20,34],[5,9,51],[13,22,36]],
   [[7,9,35],[6,27,43],[5,9,51],[4,27,32]],
   [[9,21,36],[15,20,34],[5,9,51],[4,27,32]],
   [[9,21,36],[6,27,43],[5,9,51],[13,22,36]],
   [[7,9,35],[6,27,43],[9,23,33],[13,22,36]],
   [[7,9,35],[15,20,34],[9,23,33],[4,27,32]],
   [[9,21,36],[6,27,43],[9,23,33],[4,27,32]],
   [[9,21,36],[15,20,34],[9,23,33],[13,22,36]],
   [[7,9,35],[15,20,34],[5,9,51],[13,22,36]],
   [[7,9,35],[6,27,43],[5,9,51],[4,27,32]],
   [[9,21,36],[15,20,34],[5,9,51],[4,27,32]],
   [[9,21,36],[6,27,43],[5,9,51],[13,22,36]],
   [[7,9,35],[6,27,43],[9,23,33],[13,22,36]],
   [[7,9,35],[15,20,34],[9,23,33],[4,27,32]]]

def columns (j : Fin 56) (b : Fin 4) : Codes :=
  ((matrices[j.val]?.getD [])[b.val]?).getD []

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
theorem shape : matrices.length = 56 ∧ ∀ s ∈ matrices, s.length = 4 := by
  decide +kernel

theorem matrices_valid : ∀ j : Fin 56, ∀ b : Fin 4,
    (columns j b).length = 3 ∧ rank (columns j b) = 3 ∧
      ∀ x ∈ columns j b, x ∈ layer j (2*b.val+1) := by
  decide +kernel

theorem basis_span (j : Fin 56) (b : Fin 4) :
    localSpace (columns j b) = localSpace (layer j (2*b.val+1)) := by
  have hd : 2*b.val+1 ∈ units := (show ∀ a : Fin 4, 2*a.val+1 ∈ units by decide) b
  obtain ⟨_,hr,hi⟩ := matrices_valid j b
  have hb := (Boundary.dyadic_bounds j _ hd).1
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_mono
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hi x hx,rfl⟩
  · have h : ∀ x ∈ columns j b, x < 2^8 :=
      fun x hx => (hb x (hi x hx)).trans (by decide)
    rw [← Descent.rowSpace_eq,← rank_span _ _ h,hr]
    exact (Boundary.dyadic_kummer j _ hd).1.symm

theorem basis_independent (j : Fin 56) (b : Fin 4) :
    LinearIndependent F (fun i : Fin (columns j b).length => vec ((columns j b).get i)) := by
  have he : Set.range (fun i => vec ((columns j b).get i)) = imageSet (columns j b) := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,List.get_mem _ i,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
      exact ⟨i,rfl⟩
  rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_fin,he,(matrices_valid j b).1]
  change 3 = finrank F (localSpace (columns j b))
  rw [basis_span]
  have hd : 2*b.val+1 ∈ units := (show ∀ a : Fin 4, 2*a.val+1 ∈ units by decide) b
  exact (Boundary.dyadic_kummer j _ hd).1.symm

theorem exact_matrix (v : Fin 2) {t : Nat} {u d : ℤ} (ht : 0 < t)
    (hu : Odd u) (hd : Odd d) :
    ∃ b : Fin 4, representative d = 2*b.val+1 ∧
      localSpace (columns (classify v t ht u) b) =
        localSpace ((unboundedGenerators v.val t u d).foldr Boundary.adjoin [0]) := by
  have h := (unit_rep hd).1
  simp only [units,List.mem_cons,List.not_mem_nil,or_false] at h
  let b : Fin 4 := ⟨representative d/2,by omega⟩
  have hb : representative d = 2*b.val+1 := by dsimp only [b]; omega
  refine ⟨b,hb,?_⟩
  rw [basis_span,table_of_units v ht hu hd,hb]

end TwistCompatibility.Elliptic.Dyadic
