module

public import HadwigerSevenColoringAndMinorSystems.HscDoubleStar
public import HadwigerSevenColoringAndMinorSystems.HscCompression

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace HadwigerSevenColoringAndMinorSystems

variable {V : Type} {G : SimpleGraph V} {s t : Finset V} {k : ℕ}

def crossing (G : SimpleGraph V) [DecidableRel G.Adj] (s t : Finset V) : Finset (V × V) :=
  (s ×ˢ t).filter fun edge => G.Adj edge.1 edge.2

theorem critical_cut [DecidableRel G.Adj] [DecidableEq V] [NeZero k]
    (bad : CriticalOn G (s ∪ t) k) (dis : Disjoint s t)
    (a : s.Nonempty) (b : t.Nonempty) : k ≤ (crossing G s t).card := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  have sl : s ⊂ s ∪ t :=
    (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
      ⟨y, Finset.mem_union.mpr (.inr hy), Finset.disjoint_left.mp dis.symm hy⟩
  have tl : t ⊂ s ∪ t :=
    (Finset.ssubset_iff_of_subset Finset.subset_union_right).mpr
      ⟨x, Finset.mem_union.mpr (.inl hx), Finset.disjoint_left.mp dis hx⟩
  obtain ⟨f, hf⟩ := bad.2 _ sl
  obtain ⟨g, hg⟩ := bad.2 _ tl
  by_contra! few
  let diff := fun e : V × V => f e.1 - g e.2
  obtain ⟨r, hr⟩ := spare ((crossing G s t).image diff) (lt_of_le_of_lt Finset.card_image_le few)
  have apart : ∀ u ∈ s, ∀ v ∈ t, G.Adj u v → f u ≠ r + g v := by
    intro u hu v hv uv eq
    have mem : (u,v) ∈ crossing G s t :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hv⟩, uv⟩
    exact hr (Finset.mem_image.mpr ⟨(u,v),mem,(eq_sub_iff_add_eq.mpr eq.symm).symm⟩)
  apply bad.1
  refine ⟨fun z => if z ∈ s then f z else r + g z, ?_⟩
  intro u hu v hv e
  by_cases us : u ∈ s <;> by_cases vs : v ∈ s <;> simp only [us,vs,↓reduceIte]
  · exact hf _ us _ vs e
  · exact apart _ us _ ((Finset.mem_union.mp hv).resolve_left vs) e
  · exact (apart _ vs _ ((Finset.mem_union.mp hu).resolve_left us) e.symm).symm
  exact fun eq => hg _ ((Finset.mem_union.mp hu).resolve_left us)
    _ ((Finset.mem_union.mp hv).resolve_left vs) e (add_left_cancel eq)

/-- Every smaller induced subgraph is a proper minor. -/
theorem vertex_of_minor [Fintype V] (h : MinorCritical G k) (pos : 0 < k) :
    CriticalOn G Finset.univ k := by
  refine ⟨fun p => h.1 (paint_univ.mp p), ?_⟩
  intro u hu
  have less := Finset.card_lt_card hu
  rw [Finset.card_univ] at less
  exact paint_of_induced pos (h.2 _ _ (induced_minor G u) (by
    change Fintype.card ↥u < Fintype.card V
    rwa [Fintype.card_coe]))

theorem minimum_seven [Fintype V] [DecidableRel G.Adj]
    (bad : MinorCritical G 6) (free : Excludes G 7) (v : V) :
    7 ≤ (near G Finset.univ v).card := by
  classical
  have h := critical_seven (vertex_of_minor bad (by decide)) (Finset.mem_univ v)
  by_contra! low
  exact six_center_forces_seven (v := v) bad free (by omega)

/-- Case count for two contracted edges in DNT. Each row or column
of two ones is a triangle. The opposite pair is an induced square. -/
def crossingCost (a b c d : ℕ) : ℕ :=
  a*b + c*d + a*c + b*d + (if a+b+c+d = 2 ∧ a = d ∧ b = c then 1 else 0)

theorem block_count : ∀ a b c d : Fin 2,
    a.val+b.val+c.val+d.val ≤ 1 + crossingCost a.val b.val c.val d.val := by decide

/-- One selected edge per nontrivial component of a join. The argument
does not require the join to be acyclic. -/
theorem join_components {I : Type} [Fintype I] (vertices edges : I → ℕ)
    (conn : ∀ i, vertices i ≤ edges i + 1) :
    ∑ i, vertices i ≤ (∑ i, edges i) + Fintype.card I := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => conn i)
  simpa [Finset.sum_add_distrib] using h

/-- Twice the capped cycle charge per edge, avoiding rational arithmetic. -/
def tariff (triangles squares : ℕ) := min 8 (2*triangles + squares)

theorem matching_charge {I : Type} [Fintype I] (tr sq : I → ℕ) (q : ℕ)
    (light : ∀ i, 2*tr i + sq i ≤ 8) (incident : 2*q ≤ ∑ i, sq i) :
    2*((∑ i, tr i) + q) ≤ ∑ i, tariff (tr i) (sq i) := by
  have e : ∀ i, tariff (tr i) (sq i) = 2*tr i + sq i := fun i => min_eq_right (light i)
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  omega

theorem weighted_cycle_barrier {n p m e j charge used loss after budget : ℕ}
    (density : 10*n ≤ 3*e + 7) (join : 6*(8*j+charge) ≤ 8*e+budget)
    (pick : 8*n+used ≤ 8*p+8*j+charge+8*m)
    (cost : 2*loss ≤ used) (contract : e ≤ after + m + loss)
    (cap : after + 15 ≤ 5*(n-m)) :
    4*n+512 ≤ 3*budget+144*p := by
  omega

theorem weighted_cycles {n p m e j charge used loss after triangles squares : ℕ}
    (density : 10*n ≤ 3*e + 7) (join : 6*(8*j+charge) ≤ 8*e+6*triangles+4*squares)
    (pick : 8*n+used ≤ 8*p+8*j+charge+8*m)
    (cost : 2*loss ≤ used) (contract : e ≤ after + m + loss)
    (cap : after + 15 ≤ 5*(n-m)) :
    2*n+256 ≤ 9*triangles+6*squares+72*p := by
  omega

end HadwigerSevenColoringAndMinorSystems
