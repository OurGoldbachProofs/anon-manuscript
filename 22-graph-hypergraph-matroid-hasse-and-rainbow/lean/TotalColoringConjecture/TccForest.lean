import TotalColoringConjecture.TccList
import Mathlib.Combinatorics.SimpleGraph.Acyclic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem forestThin (h : G.IsAcyclic) : Thin G 1 := by
  classical
  rintro H a ⟨x,y,e⟩
  let : Nonempty H.support := ⟨⟨x,e.mem_support_left⟩⟩
  let J := H.induce H.support
  have c := ((h.anti a).induce H.support).ncard_edgeSet_add_one_le_card
  change J.edgeSet.ncard + 1 ≤ Nat.card H.support at c
  rw [Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, J.card_edgeSet] at c
  have b : J.minDegree ≤ 1 := by
    by_contra! n
    have q : ∑ _ : H.support, 2 ≤ ∑ v, J.degree v :=
      Finset.sum_le_sum fun v _ => (show 2 ≤ J.minDegree by omega).trans (J.minDegree_le_degree v)
    rw [J.sum_degrees_eq_twice_card_edges,Finset.sum_const,Finset.card_univ,smul_eq_mul] at q
    omega
  obtain ⟨v,w⟩ := J.exists_minimal_degree_vertex
  rw [w,H.degree_induce_support] at b
  refine ⟨v,?_,?_⟩
  · rw [deg_eq]
    exact (H.degree_pos_iff_exists_adj _).mpr (H.mem_support.mp v.property)
  · rwa [deg_eq]

theorem forest [DecidableRel G.Adj] (h : G.IsAcyclic) (a : 2 ≤ G.maxDegree) :
    Choosable G (G.maxDegree+1) :=
  (forestThin h).listBound (D := G.maxDegree)
    (fun x => by rw [deg_eq]; exact G.degree_le_maxDegree x) (by omega) (by omega)

theorem forestExact [Nonempty V] [DecidableRel G.Adj] (h : G.IsAcyclic)
    (a : 2 ≤ G.maxDegree) : Exact G (G.maxDegree+1) :=
  ⟨(forest h a).total,fun _ t => t.lower⟩

theorem forestOne [DecidableRel G.Adj] (h : G.IsAcyclic) (a : G.maxDegree = 1) : Exact G 3 := by
  have q : Choosable G 3 := (forestThin h).listBound (D := 1)
    (fun x => by rw [deg_eq,← a]; exact G.degree_le_maxDegree x) (by decide) (by decide)
  refine ⟨q.total,?_⟩
  obtain ⟨x,y,r⟩ : ∃ x y, G.Adj x y := by
    by_contra! t
    have : G = ⊥ := by ext; simp [t]
    simp [this] at a
  rintro k ⟨v,e,t⟩
  have := t.vb x
  have := t.vb y
  have := t.eb r
  have := t.inc r
  have := t.vert r
  have b := t.inc r.symm
  rw [← t.sym r] at b
  omega

omit [Fintype V] in
theorem edgeless [Nonempty V] : Exact (⊥ : SimpleGraph V) 1 := by
  refine ⟨Choosable.total (fun L => emptyLists (fun _ _ q => q) (by decide) L),?_⟩
  rintro k ⟨v,e,t⟩
  exact Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (t.vb (Classical.arbitrary V)))

omit [Fintype V] in
theorem voidExact [IsEmpty V] : Exact G 0 := by
  exact ⟨⟨fun _ => 0,fun _ _ => 0,⟨fun _ => rfl,fun {x} => isEmptyElim x,
    fun {x} => isEmptyElim x,fun {x} => isEmptyElim x⟩,fun x => isEmptyElim x,
    fun {x} => isEmptyElim x⟩, fun _ _ => Nat.zero_le _⟩

end TotalColoringConjecture
