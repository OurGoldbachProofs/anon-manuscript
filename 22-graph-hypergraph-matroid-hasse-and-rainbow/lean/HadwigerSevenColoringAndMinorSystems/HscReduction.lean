module

public import HadwigerSevenColoringAndMinorSystems.HscGlue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace HadwigerSevenColoringAndMinorSystems

variable {V : Type} {G : SimpleGraph V} {v : V} {I : Finset V} {k : ℕ}

def Stable (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y

def MinorCritical [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ¬G.Colorable k ∧ ∀ (W : Type) [Fintype W] (H : SimpleGraph W), IsMinor H G →
    Fintype.card W < Fintype.card V → H.Colorable k

theorem mono_charge [DecidableEq V] {s : Finset V} (sub : I ⊆ s) (c : V → Fin k)
    (a : Fin k) (mono : ∀ x ∈ I, c x = a) :
    (s.image c).card + I.card ≤ s.card + 1 := by
  have cover : s.image c ⊆ insert a ((s \ I).image c) := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    by_cases hi : x ∈ I
    · exact Finset.mem_insert.mpr (.inl (mono x hi))
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hi⟩, rfl⟩)
  have m := (Finset.card_le_card cover).trans (Finset.card_insert_le _ _)
  have l : ((s \ I).image c).card ≤ (s \ I).card := Finset.card_image_le
  have := Finset.card_sdiff_add_card_eq_card sub
  omega

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem star_trace (h : MinorCritical G k) (ne : I.Nonempty)
    (sub : I ⊆ near G Finset.univ v) (ind : Stable G I) :
    ∃ (c : V → Fin k) (a : Fin k), ProperOn G (Finset.univ.erase v) c ∧
      ∀ x ∈ I, c x = a := by
  have vi : v ∉ I := fun hv => (near_mem.mp (sub hv)).2.ne rfl
  let W := {x : V // x ∉ I}
  let r : W := ⟨v, vi⟩
  let f : V → W := fun x => if hx : x ∈ I then r else ⟨x, hx⟩
  have here : ∀ x ∈ I, f x = r := by
    intro x hx
    exact dite_eq_left hx
  have there : ∀ x, x ∉ I → (f x).val = x := by
    intro x hx
    simp [f, hx]
  have onto : Function.Surjective f := fun y => ⟨y.val, Subtype.ext (there _ y.property)⟩
  have star : ∀ i : W, ∀ x, f x = i → x = i.val ∨ G.Adj i.val x := by
    intro i x hx
    subst i
    by_cases hi : x ∈ I
    · rw [here x hi]
      exact .inr (near_mem.mp (sub hi)).2
    exact .inl (there x hi).symm
  have linked : ∀ i, Linked G.Adj {x | f x = i} := by
    intro i P step x hx y hy px
    have root : i.val ∈ {z | f z = i} := Subtype.ext (there _ i.property)
    have center : P i.val := by
      rcases star i x hx with e | e
      · exact e ▸ px
      exact step x hx i.val root e.symm px
    rcases star i y hy with e | e
    · exact e.symm ▸ center
    exact step i.val root y hy e center
  obtain ⟨z, hz⟩ := ne
  have lt : Fintype.card W < Fintype.card V :=
    Fintype.card_subtype_lt (x := z) (fun a => a hz)
  obtain ⟨c⟩ := h.2 _ _ (contraction_minor f onto linked) lt
  refine ⟨fun x => c (f x), c r, ?_, fun x hx => congrArg c (here x hx)⟩
  intro x hx y hy e
  have xn := (Finset.mem_erase.mp hx).1
  have yn := (Finset.mem_erase.mp hy).1
  have diff : f x ≠ f y := by
    intro eq
    by_cases xi : x ∈ I <;> by_cases yi : y ∈ I
    · exact ind x xi y yi e
    · exact yn ((there y yi).symm.trans (congrArg Subtype.val (eq.symm.trans (here x xi))))
    · exact xn ((there x xi).symm.trans (congrArg Subtype.val (eq.trans (here y yi))))
    exact e.ne ((there x xi).symm.trans ((congrArg Subtype.val eq).trans (there y yi)))
  exact c.valid ⟨diff, x, y, rfl, rfl, e⟩

theorem dirac_saving (h : MinorCritical G k) (ne : I.Nonempty)
    (sub : I ⊆ near G Finset.univ v) (ind : Stable G I) :
    k + I.card ≤ (near G Finset.univ v).card + 1 := by
  obtain ⟨c, a, hc, mono⟩ := star_trace h ne sub ind
  have all : k ≤ ((near G Finset.univ v).image c).card := by
    apply le_of_not_gt
    exact fun lt => h.1 (paint_univ.mp (extend_color hc lt))
  exact (Nat.add_le_add_right all I.card).trans (mono_charge sub c a mono)

theorem independent_neighborhood_bound (h : MinorCritical G 6) (deg : (near G Finset.univ v).card = 9)
    (sub : I ⊆ near G Finset.univ v) (ind : Stable G I) : I.card ≤ 4 := by
  by_contra a
  have b := dirac_saving h (Finset.card_pos.mp (by omega)) sub ind
  omega

theorem critical_degree6_clique (h : MinorCritical G 6) (deg : (near G Finset.univ v).card = 6) :
    CompleteOn G (near G Finset.univ v) := by
  intro x hx y hy ne
  by_contra miss
  have st : Stable G {x, y} := by
    intro a ha b hb e
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact e.ne rfl
    · exact miss e
    · exact miss e.symm
    exact e.ne rfl
  have sub : ({x, y} : Finset V) ⊆ near G Finset.univ v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    exact hy
  have b := dirac_saving h (Finset.insert_nonempty _ _) sub st
  rw [Finset.card_insert_of_notMem (by simpa using ne), Finset.card_singleton, deg] at b
  omega

theorem six_center_forces_seven (h : MinorCritical G 6) (free : Excludes G 7)
    (deg : (near G Finset.univ v).card = 6) : False := by
  let s := insert v (near G Finset.univ v)
  have c : s.card = 7 := by
    have absent : v ∉ near G Finset.univ v := fun hv => (near_mem.mp hv).2.ne rfl
    rw [show s = _ from rfl, Finset.card_insert_of_notMem absent, deg]
  let f := (Finset.equivFinOfCardEq c).symm
  apply free
  apply subgraph_minor (fun i => (f i).val) (Subtype.val_injective.comp f.injective)
  intro i j e
  have ne : (f i).val ≠ (f j).val := (Subtype.val_injective.comp f.injective).ne e.ne
  have a := Finset.mem_insert.mp (f i).property
  have b := Finset.mem_insert.mp (f j).property
  rcases a with a | a <;> rcases b with b | b
  · exact (ne (a.trans b.symm)).elim
  · exact a.symm ▸ (near_mem.mp b).2
  · exact b.symm ▸ (near_mem.mp a).2.symm
  exact critical_degree6_clique h deg _ a _ b ne

end HadwigerSevenColoringAndMinorSystems
