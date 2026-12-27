module

public import StructuralGraphsAndMatroidFlow.SpecPetersenCuts
public import StructuralGraphsAndMatroidFlow.SpecTreeEquivalence

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Matrix SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace Spectral

variable {V E : Type*}

/-- The loopless simple projection retains one adjacency per endpoint pair. -/
def projection (p q : E → V) := fromEdgeSet (Set.range fun e => s(p e, q e))

def edgeFactor (p q : E → V) (L : Finset E) : Prop :=
  (∀ e ∈ L, p e ≠ q e) ∧ ∀ x : V, ∃! e, e ∈ L ∧ (p e = x ∨ q e = x)

/-- Lifting chooses a single label for each matched unordered pair. -/
lemma liftFactor [Fintype E] (p q : E → V) {M : (projection p q).Subgraph}
    (h : M.IsPerfectMatching) : ∃ L, edgeFactor p q L := by
  classical
  have ex (m : M.edgeSet) : ∃ e, s(p e, q e) = m.val := by
    have he : m.val ∈ (projection p q).edgeSet := M.edgeSet_subset m.property
    change m.val ∈ (fromEdgeSet (Set.range fun e => s(p e, q e))).edgeSet at he
    rw [edgeSet_fromEdgeSet] at he
    exact he.1
  choose f hf using ex
  refine ⟨(Set.range f).toFinset, ?_, ?_⟩
  · intro e he
    obtain ⟨m, rfl⟩ := Set.mem_toFinset.mp he
    have hh := (projection p q).not_isDiag_of_mem_edgeSet (M.edgeSet_subset m.property)
    rw [← hf m] at hh
    exact hh
  · intro x
    obtain ⟨y, hy, hu⟩ := h.1 (h.2 x)
    let m : M.edgeSet := ⟨s(x,y), hy⟩
    refine ⟨f m, ⟨Set.mem_toFinset.mpr ⟨m, rfl⟩, ?_⟩, ?_⟩
    · have he : s(p (f m), q (f m)) = s(x,y) := hf m
      rcases Sym2.eq_iff.mp he with hh | hh
      · exact .inl hh.1
      · exact .inr hh.2
    · rintro e ⟨he, hin⟩
      obtain ⟨u, rfl⟩ := Set.mem_toFinset.mp he
      have hx : x ∈ u.val := by
        rw [← hf u, Sym2.mem_iff]
        exact hin.imp Eq.symm Eq.symm
      obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hx
      have hz' : M.Adj x z := by
        rw [← Subgraph.mem_edgeSet, ← hz]
        exact u.property
      rw [hu _ hz'] at hz
      exact congrArg f (Subtype.ext hz)

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- Petersen's theorem with distinct labels for parallel edges and loops
counted twice in degree. A one-edge cut is forbidden. -/
theorem petersenMultigraph (p q : E → V) (h : ∀ x, incidences p q x = 3)
    (hb : noBridge p q) : ∃ L, edgeFactor p q L := by
  obtain ⟨M, hM⟩ := petersenSupport p q (projection p q)
    (fun e he => ⟨⟨e, rfl⟩, he⟩) h hb
  exact liftFactor _ _ hM

variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma simpleEndsAdjacent (e : G.edgeSet) : G.Adj (firstEnd G e) (lastEnd G e) := by
  rw [← mem_edgeSet, ends]
  exact e.property

lemma simpleIncidences (x : V) :
    incidences (firstEnd G) (lastEnd G) x = G.degree x := by
  have hl : lap (firstEnd G) (lastEnd G) x x = (G.degree x : ℤ) := by
    rw [simpleLaplacian]
    simp [lapMatrix, degMatrix]
  apply Nat.cast_injective (R := ℤ)
  rw [← hl, incidences, Nat.cast_sum, lap, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h := (simpleEndsAdjacent G e).ne
  simp only [Matrix.transpose_apply, directedInc, Matrix.of_apply]
  by_cases hs : firstEnd G e = x
  · have ht : lastEnd G e ≠ x := fun eq => h (hs.trans eq.symm)
    simp [hs, ht, Ne.symm ht]
  by_cases ht : lastEnd G e = x
  · simp [ht, hs, Ne.symm hs]
  simp [hs, ht, Ne.symm hs, Ne.symm ht]

lemma simpleBoundary (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    noBridge (firstEnd G) (lastEnd G) := by
  classical
  intro U hU
  rw [boundary, Finset.sum_boole, Nat.cast_id] at hU
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hU
  have hx : crosses U (firstEnd G e) (lastEnd G e) := by
    have hm : e ∈ Finset.univ.filter (fun f => crosses U (firstEnd G f) (lastEnd G f)) := by rw [he]; simp
    exact (Finset.mem_filter.mp hm).2
  have single (f : G.edgeSet) (hf : crosses U (firstEnd G f) (lastEnd G f)) : f = e := by
    apply Finset.mem_singleton.mp
    rw [← he]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
  have ha := hb e e.property
  rw [← ends G e, isBridge_iff, not_not, ends] at ha
  have closed (i j : V) (h : (G.deleteEdges {e.val}).Adj i j) (hi : i ∈ U) :
      j ∈ U := by
    by_contra hj
    have hh := G.deleteEdges_adj.mp h
    let f : G.edgeSet := ⟨s(i,j), hh.1⟩
    have heq : s(firstEnd G f, lastEnd G f) = s(i,j) := ends G f
    have hf : crosses U (firstEnd G f) (lastEnd G f) := by
      rcases Sym2.eq_iff.mp heq with h' | h' <;> simp [crosses, h'.1, h'.2, hi, hj]
    exact hh.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val (single f hf)))
  rcases hx with h | h
  · exact h.2 (closeWalk (U : Set V) closed ha.some h.1)
  · exact h.2 (closeWalk (U : Set V) closed ha.symm.some h.1)

theorem petersenSimple (h : G.IsRegularOfDegree 3)
    (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∃ M : G.Subgraph, M.IsPerfectMatching :=
  petersenSupport (firstEnd G) (lastEnd G) G (fun e _ => simpleEndsAdjacent G e)
    (fun x => (simpleIncidences G x).trans (h x)) (simpleBoundary G hb)

end Spectral
end StructuralGraphsAndMatroidFlow
