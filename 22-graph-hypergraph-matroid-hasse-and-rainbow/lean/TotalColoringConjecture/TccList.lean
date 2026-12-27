import TotalColoringConjecture.TccRemove

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {V : Type*} {G : SimpleGraph V} {x y : V} {k : ℕ}

structure Lists (V : Type*) (k : ℕ) where
  vert : V → Finset ℕ
  edge : V → V → Finset ℕ
  sym : ∀ x y, edge x y = edge y x
  vs : ∀ x, k ≤ (vert x).card
  es : ∀ x y, k ≤ (edge x y).card

def FromLists (G : SimpleGraph V) (L : Lists V k) : Prop :=
  ∃ v e, Proper G v e ∧ (∀ x, v x ∈ L.vert x) ∧ ∀ ⦃x y⦄, G.Adj x y → e x y ∈ L.edge x y

def Choosable (G : SimpleGraph V) (k : ℕ) : Prop := ∀ L : Lists V k, FromLists G L

theorem Choosable.total (h : Choosable G k) : Total G k := by
  obtain ⟨v,e,p,a,b⟩ := h ⟨fun _ => Finset.range k,fun _ _ => Finset.range k,
    fun _ _ => rfl,fun _ => by simp,fun _ _ => by simp⟩
  exact ⟨v,e,p,fun x => Finset.mem_range.mp (a x),fun t => Finset.mem_range.mp (b t)⟩

variable [Fintype V] {L : Lists V k}

theorem restore (q : G.Adj x y) (a : 2 * deg G x < k) (b : deg G x + deg G y ≤ k)
    (t : FromLists (cut G x y) L) : FromLists G L := by
  classical
  obtain ⟨v,e,p,hv,he⟩ := t
  let H := cut G x y
  let U := (nb H x).image (e x)
  let W := insert (v y) ((nb H y).image (e y))
  have hx : U.card ≤ deg H x := Finset.card_image_le
  have hy : W.card ≤ deg H y + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
  have hxy := cut_degree q
  change deg H x + 1 = _ ∧ deg H y + 1 = _ at hxy
  obtain ⟨c,hc,nc⟩ := chooseOutside (L.edge x y) (U ∪ W)
    (lt_of_le_of_lt (Finset.card_union_le _ _) (by have := L.es x y; omega))
  have c₁ : ∀ z, H.Adj x z → c ≠ e x z := by
    intro z hz r
    exact nc (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,memnb.mpr hz,r.symm⟩))
  have c₂ : ∀ z, H.Adj y z → c ≠ e y z := by
    intro z hz r
    exact nc (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨z,memnb.mpr hz,r.symm⟩)))
  have cv : v y ≠ c := fun r => nc (Finset.mem_union_right _ (Finset.mem_insert.mpr (.inl r.symm)))
  let f := patch e x y c
  have pf : EdgeProper G f := insertEdge ⟨p.sym,p.inj⟩ c₁ c₂
  obtain ⟨d,hd,nd⟩ := chooseOutside (L.vert x) ((nb G x).image v ∪ (nb G x).image (f x))
    (lt_of_le_of_lt (Finset.card_union_le _ _) (lt_of_le_of_lt
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      (by rw [← two_mul]; exact a.trans_le (L.vs x))))
  let w := fun z => if z = x then d else v z
  have dx : ∀ z, G.Adj x z → d ≠ v z := by
    intro z h r
    exact nd (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,memnb.mpr h,r.symm⟩))
  refine ⟨w,f,⟨pf.sym,?_,?_,pf.inj⟩,?_,?_⟩
  · intro u z h
    by_cases hu : u = x
    · subst u
      simpa [w,h.ne.symm] using dx z h
    by_cases hz : z = x
    · subst z
      simpa [w,hu] using (dx u h.symm).symm
    simp only [w,ite_eq_right hu,ite_eq_right hz]
    exact p.vert ⟨h,by simp [Pair,hu,hz]⟩
  · intro u z h
    by_cases hu : u = x
    · subst u
      simp only [w,ite_eq_left rfl]
      exact fun r => nd (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,memnb.mpr h,r.symm⟩))
    simp only [w, ite_eq_right hu]
    by_cases r : Pair x y u z
    · rw [show f u z = c from patched e c r]
      rcases r with r|r
      · exact (hu r.1).elim
      · exact r.1.symm ▸ cv
    rw [show f u z = e u z from kept e c r]
    exact p.inc ⟨h,r⟩
  · intro u
    by_cases hu : u = x
    · subst u; simpa [w] using hd
    simp [w,hu,hv u]
  intro u z h
  by_cases r : Pair x y u z
  · rw [show f u z = c from patched e c r]
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hc
    · rw [L.sym]; exact hc
  rw [show f u z = e u z from kept e c r]
  exact he ⟨h,r⟩

omit [Fintype V] in
theorem emptyLists (h : ∀ x y, ¬G.Adj x y) (hk : 0 < k) (L : Lists V k) :
    FromLists G L := by
  have s : ∀ x, ∃ a, a ∈ L.vert x :=
    fun x => Finset.card_pos.mp (hk.trans_le (L.vs x))
  choose v hv using s
  exact ⟨v,fun _ _ => 0,⟨fun _ => rfl, fun q => (h _ _ q).elim, fun q => (h _ _ q).elim,
    fun q => (h _ _ q).elim⟩,hv,fun _ _ q => (h _ _ q).elim⟩

theorem eliminate (hk : 0 < k)
    (rule : ∀ H ≤ G, (∃ a b, H.Adj a b) →
      ∃ a b, H.Adj a b ∧ 2 * deg H a < k ∧ deg H a + deg H b ≤ k) : Choosable G k := by
  intro L
  by_contra hn
  obtain ⟨H,h,fail,ih⟩ := minimalFailure (fun J => FromLists J L) hn
  by_cases q : ∃ a b, H.Adj a b
  · obtain ⟨a,b,r,u,w⟩ := rule H h q
    exact fail (restore r u w (ih _ (cut_lt r)))
  push Not at q
  exact fail (emptyLists q hk L)

def Thin (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ H ≤ G, (∃ a b, H.Adj a b) → ∃ x, 0 < deg H x ∧ deg H x ≤ d

theorem Thin.listBound {d D : ℕ} (t : Thin G d) (h : ∀ x, deg G x ≤ D)
    (a : 2*d < k) (b : d+D ≤ k) : Choosable G k := by
  apply eliminate (by omega)
  intro H q e
  obtain ⟨x,hx,s⟩ := t H q e
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hx
  have := (deg_mono q y).trans (h y)
  exact ⟨x,y,memnb.mp hy,by omega,by omega⟩

theorem twoDegenerate {D : ℕ} (t : Thin G 2) (h : ∀ x, deg G x ≤ D) (a : 3 ≤ D) :
    Choosable G (D+2) := t.listBound h (by omega) (by omega)

end TotalColoringConjecture
