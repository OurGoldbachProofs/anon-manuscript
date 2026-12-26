import AlgebraicLifting.Convex.Paving

/-! Separate a compact set from the exterior of a neighbourhood by finitely
many coordinate hyperplanes, then retain the cells meeting the compact set. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Convex
open MeasureTheory Set Filter Topology
open scoped Pointwise
variable {ι : Type} [Fintype ι]

def separates (c : ι × ℝ) (z : (ι → ℝ) × (ι → ℝ)) : Prop :=
  z.1 c.1 < c.2 ∧ c.2 < z.2 c.1 ∨ z.2 c.1 < c.2 ∧ c.2 < z.1 c.1

omit [Fintype ι] in
theorem pave_cells (P U : Set (ι → ℝ)) (L : Finset (ι × ℝ)) (a b : ι → ℝ)
    (h : ∀ x ∈ P ∩ Icc a b, ∀ y ∈ Icc a b, y ∉ U → ∃ c ∈ L, separates c (x,y)) :
    ∃ S, Paved S ∧ P ∩ Icc a b ⊆ S ∧ S ⊆ U ∩ Icc a b := by
  classical
  induction L using Finset.induction_on generalizing a b with
  | empty =>
    rcases (P ∩ Icc a b).eq_empty_or_nonempty with he|⟨x,hx⟩
    · exact ⟨∅,.empty,he.subset,empty_subset _⟩
    refine ⟨_,.box a b,inter_subset_right,subset_inter ?_ Subset.rfl⟩
    intro y hy
    by_contra hn
    simpa using h x hx y hy hn
  | @insert c L _ ih =>
    obtain ⟨i,t⟩ := c
    have aux (B : Set (ι → ℝ)) (e : ∃ u v, B = Icc u v) (hs : B ⊆ Icc a b)
        (hn : ∀ x ∈ B, ∀ y ∈ B, ¬ separates (i,t) (x,y)) :
        ∃ S, Paved S ∧ P ∩ B ⊆ S ∧ S ⊆ U ∩ B := by
      obtain ⟨u,v,rfl⟩ := e
      apply ih
      intro x hx y hy hu
      obtain ⟨c,hc,hxy⟩ := h x ⟨hx.1,hs hx.2⟩ y (hs hy) hu
      refine ⟨c,(Finset.mem_insert.mp hc).resolve_left ?_,hxy⟩
      rintro rfl
      exact hn x hx.2 y hy hxy
    obtain ⟨S,p,l,s⟩ := aux (Icc a b ∩ {x | x i ≤ t}) ⟨_,_,lower_box _ _ _ _⟩
      inter_subset_left (fun x hx y hy => fun h' => h'.elim
        (fun e => (not_lt.mpr hy.2) e.2) (fun e => (not_lt.mpr hx.2) e.2))
    obtain ⟨T,q,r,u⟩ := aux (Icc a b ∩ {x | t ≤ x i}) ⟨_,_,upper_box _ _ _ _⟩
      inter_subset_left (fun x hx y hy => fun h' => h'.elim
        (fun e => (not_lt.mpr hx.2) e.1) (fun e => (not_lt.mpr hy.2) e.1))
    refine ⟨_,.join i t (fun _ hx => (s hx).2.2) (fun _ hx => (u hx).2.2) p q,?_,?_⟩
    · intro x hx
      exact (le_total (x i) t).imp (fun h' => l ⟨hx.1,hx.2,h'⟩) (fun h' => r ⟨hx.1,hx.2,h'⟩)
    exact union_subset (fun _ hx => ⟨(s hx).1,(s hx).2.1⟩) (fun _ hx => ⟨(u hx).1,(u hx).2.1⟩)

theorem pave_neighbourhood {P U : Set (ι → ℝ)} (h : IsCompact P) (ho : IsOpen U)
    (hp : P ⊆ U) : ∃ S, Paved S ∧ P ⊆ S ∧ S ⊆ U := by
  obtain ⟨a,ha⟩ := h.isBounded.bddBelow
  obtain ⟨b,hb⟩ := h.isBounded.bddAbove
  let G := fun c : ι × ℝ => {z | separates c z}
  have go (c) : IsOpen (G c) := by
    have u := (continuous_apply (A := fun _ : ι => ℝ) c.1).comp
      (continuous_fst (Y := ι → ℝ))
    have v := (continuous_apply (A := fun _ : ι => ℝ) c.1).comp
      (continuous_snd (X := ι → ℝ))
    exact ((isOpen_lt u continuous_const).inter (isOpen_lt continuous_const v)).union
      ((isOpen_lt v continuous_const).inter (isOpen_lt continuous_const u))
  have cov : P ×ˢ (Icc a b ∩ Uᶜ) ⊆ ⋃ c, G c := by
    rintro ⟨x,y⟩ ⟨hx,_,hy⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show x ≠ y by rintro rfl; exact hy (hp hx))
    rcases hi.lt_or_gt with h'|h'
    · obtain ⟨t,ht⟩ := exists_between h'
      exact mem_iUnion.mpr ⟨(i,t),Or.inl ht⟩
    obtain ⟨t,ht⟩ := exists_between h'
    exact mem_iUnion.mpr ⟨(i,t),Or.inr ht⟩
  obtain ⟨L,hl⟩ := (h.prod (isCompact_Icc.inter_right ho.isClosed_compl)).elim_finite_subcover G go cov
  obtain ⟨S,p,l,s⟩ := pave_cells P U L a b (fun x hx y hy hu => by
    obtain ⟨c,hc,he⟩ := mem_iUnion₂.mp (hl (show (x,y) ∈ P ×ˢ _ from ⟨hx.1,hy,hu⟩))
    exact ⟨c,hc,he⟩)
  exact ⟨_,p,fun _ hx => l ⟨hx,ha hx,hb hx⟩,s.trans inter_subset_left⟩

end AlgebraicLifting.Convex
