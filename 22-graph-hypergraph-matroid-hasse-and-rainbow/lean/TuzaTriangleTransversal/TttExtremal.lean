import TuzaTriangleTransversal.TttIntersections
import TuzaTriangleTransversal.TttCut

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

def four : Family (Edge (Fin 4)) :=
  {face 0 1 2,face 0 1 3,face 0 2 3,face 1 2 3}

def five : Family (Edge (Fin 5)) :=
  {face 0 1 2,face 0 1 3,face 0 1 4,face 0 2 3,face 0 2 4,
    face 0 3 4,face 1 2 3,face 1 2 4,face 1 3 4,face 2 3 4}

theorem four_eq : four = graphFamily (⊤ : SimpleGraph (Fin 4)) := by
  have h : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z → face x y z ∈ four := by decide
  ext t
  rw [mem_graphFamily]
  constructor
  · intro ht
    simp only [four,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    all_goals refine ⟨_,_,_,?_,?_,?_,rfl⟩ <;> decide
  · rintro ⟨x,y,z,a,b,c,rfl⟩
    exact h x y z a.ne b.ne c.ne

theorem five_eq : five = graphFamily (⊤ : SimpleGraph (Fin 5)) := by
  have h : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z → face x y z ∈ five := by decide
  ext t
  rw [mem_graphFamily]
  constructor
  · intro ht
    simp only [five,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals refine ⟨_,_,_,?_,?_,?_,rfl⟩ <;> decide
  · rintro ⟨x,y,z,a,b,c,rfl⟩
    exact h x y z a.ne b.ne c.ne

theorem four_degree : ∀ e ∈ supp four, (four.filter (e ∈ ·)).card = 2 := by decide

theorem five_degree : ∀ e ∈ supp five, (five.filter (e ∈ ·)).card = 3 := by decide

variable {E : Type} [DecidableEq E]

theorem incidence_lower {F : Family E} (hf : Proper F) (d : ℕ)
    (hd : ∀ e ∈ supp F, (F.filter (e ∈ ·)).card ≤ d) : F.card ≤ tau F * d := by
  obtain ⟨C,hc,e⟩ := minimum hf
  let f := fun e => F.filter (e ∈ ·)
  have hs : F ⊆ C.biUnion f := by
    intro t ht
    obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp (hc t ht)
    exact Finset.mem_biUnion.mpr ⟨x,hy,Finset.mem_filter.mpr ⟨ht,hx⟩⟩
  have h : ∀ x ∈ C, (f x).card ≤ d := by
    intro x _
    rcases (f x).eq_empty_or_nonempty with he|⟨t,ht⟩
    · simp [he]
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp ht
    exact hd _ (part_supp ha hb)
  rw [← e]
  exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_card_nsmul _ _ _ h))

theorem four_exact : nu four = 1 ∧ tau four = 2 := by
  have hf : Triangles four := four_eq.symm ▸ graph_tri (⊤ : SimpleGraph (Fin 4))
  have hi : ∀ t ∈ four, ∀ u ∈ four, ¬ Disjoint t u := by
    simp [four,face]
  obtain ⟨P,hp,pp,ep⟩ := maximum four
  have hn : P.card ≤ 1 := Finset.card_le_one.mpr (fun t ht u hu =>
    by by_contra h; exact hi t (hp ht) u (hp hu) (pp ht hu h))
  have h := incidence_lower hf.proper 2 (fun e he => (four_degree e he).le)
  rw [show four.card = 4 by decide] at h
  have := intersecting_cover hf hi
  have := tripleBound hf
  omega

set_option maxHeartbeats 1500000 in
theorem five_no_three : ∀ t ∈ five, ∀ u ∈ five, ∀ v ∈ five,
    Disjoint t u → Disjoint t v → ¬ Disjoint u v := by
  intro t ht u hu v hv dt du
  simp only [five,Finset.mem_insert,Finset.mem_singleton] at ht hu hv
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [face] at dt <;>
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [face] at du ⊢

theorem five_exact : nu five = 2 ∧ tau five = 4 := by
  have hf : Triangles five := five_eq.symm ▸ graph_tri (⊤ : SimpleGraph (Fin 5))
  have hn : nu five ≤ 2 := by
    obtain ⟨P,hp,pp,ep⟩ := maximum five
    rw [← ep]
    by_contra! h
    obtain ⟨t,ht,u,hu,v,hv,a,b,c⟩ := Finset.two_lt_card.mp h
    exact five_no_three t (hp ht) u (hp hu) v (hp hv) (pp ht hu a) (pp ht hv b) (pp hu hv c)
  have h := incidence_lower hf.proper 3 (fun e he => (five_degree e he).le)
  rw [show five.card = 10 by decide] at h
  let C : Finset (Edge (Fin 5)) := {s(0,1),s(2,3),s(2,4),s(3,4)}
  have hc : Hits C five := by simp [Hits,C,five,face]
  have hu := cover_le hc
  rw [show C.card = 4 by unfold C; decide] at hu
  have := tripleBound hf
  omega

end TuzaTriangleTransversal
