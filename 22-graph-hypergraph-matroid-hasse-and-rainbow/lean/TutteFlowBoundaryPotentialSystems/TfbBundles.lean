import TutteFlowBoundaryPotentialSystems.TfbLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb.Block

variable {V E : Type} [DecidableEq V] [Fintype E]
  {G : Network V E} {X : Finset V} {K : ℕ}

def low (G : Network V E) (X : Finset V) := X.filter (fun v => deg G v = 4)
def high (G : Network V E) (X : Finset V) := X.filter (fun v => 5 ≤ deg G v)

abbrev Obj (G : Network V E) (X : Finset V) :=
  ↥(spanEdges G (high G X)) ⊕ ↥(low G X)

def left (e : ↥(spanEdges G (high G X))) : ↥(high G X) :=
  ⟨G.src e, (inner.mp e.property).1⟩

def right (e : ↥(spanEdges G (high G X))) : ↥(high G X) :=
  ⟨G.tgt e, (inner.mp e.property).2.1⟩

def tip (G : Network V E) (s : V) (e : E) : V :=
  if G.src e = s then G.tgt e else G.src e

theorem low_mem {s : V} : s ∈ low G X ↔ s ∈ X ∧ deg G s = 4 := Finset.mem_filter
theorem high_mem {s : V} : s ∈ high G X ↔ s ∈ X ∧ 5 ≤ deg G s := Finset.mem_filter

theorem tip_spec {s : V} {e : E} (he : e ∈ rim G {s}) :
    (G.src e = s ∧ G.tgt e = tip G s e ∧ s ≠ tip G s e) ∨
    (G.tgt e = s ∧ G.src e = tip G s e ∧ s ≠ tip G s e) := by
  simp only [border, Finset.mem_singleton] at he
  unfold tip
  grind

variable [Fintype V] [DecidableEq E]

theorem tip_inj (R : Region G X K) {s : V} {e f : E} (he : e ∈ rim G {s}) (hf : f ∈ rim G {s})
    (eq : tip G s e = tip G s f) : e = f := by
  have a := tip_spec he
  have b := tip_spec hf
  apply Finset.card_le_one.mp (R.thin s (tip G s e)) e _ f
  all_goals simp only [inner, Finset.mem_insert, Finset.mem_singleton]; grind

theorem spoke (R : Region G X K) {s : V} (hs : s ∈ low G X) {e : E}
    (he : e ∈ rim G {s}) : e ∈ spanEdges G X ∧ tip G s e ∈ high G X ∧ K - 2 ≤ deg G (tip G s e) := by
  obtain ⟨h,d⟩ := low_mem.mp hs
  have t := tip_spec he
  have ho : e ∉ rim G X := fun hg => by have := R.level; have := root_total R hg h he; omega
  have a : e ∈ spanEdges G X := by
    simp only [inner, border] at ho ⊢
    grind
  have b := pair_total R a
  have c := R.level
  refine ⟨a,high_mem.mpr ⟨?_,?_⟩,?_⟩
  · rw [inner] at a
    grind
  all_goals rcases t with ⟨p,q,_⟩ | ⟨p,q,_⟩ <;> rw [p,q] at b <;> omega

def nb (R : Region G X K) (s : ↥(low G X)) (e : ↥(rim G {s.val})) : ↥(high G X) :=
  ⟨tip G s e,(spoke R s.property e.property).2.1⟩

def pins (R : Region G X K) : Obj G X → Finset ↥(high G X) :=
  Sum.elim (fun e => {left e,right e}) fun s => Finset.univ.image (nb R s)

def bundle (G : Network V E) (X : Finset V) : Obj G X → Finset E :=
  Sum.elim (fun e => {e.val}) fun s => rim G {s.val}

theorem pin_size (R : Region G X K) (j : Obj G X) : 2 ≤ (pins R j).card := by
  cases j with
  | inl e =>
    have ne : left e ≠ right e := fun h => (inner.mp e.property).2.2 (congrArg Subtype.val h)
    simp [pins, ne]
  | inr s =>
    have inj : Function.Injective (nb R s) :=
      fun a b h => Subtype.ext (tip_inj R a.property b.property (congrArg Subtype.val h))
    change 2 ≤ (Finset.univ.image (nb R s)).card
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe]
    exact le_trans (by decide : 2 ≤ 4) (low_mem.mp s.property).2.ge

theorem high_exists (R : Region G X K) : Nonempty ↥(high G X) := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) R.size)
  by_cases h : 5 ≤ deg G v
  · exact ⟨⟨v,high_mem.mpr ⟨hv,h⟩⟩⟩
  have d := R.mind v hv
  obtain ⟨e,he⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) d)
  exact ⟨⟨_,(spoke R (low_mem.mpr ⟨hv,by omega⟩) he).2.1⟩⟩

theorem covered (R : Region G X K) {e : E} :
    e ∈ spanEdges G X ↔ ∃ j, e ∈ bundle G X j := by
  constructor
  · intro he
    obtain ⟨hs,ht,n⟩ := inner.mp he
    have a := R.mind _ hs
    have b := R.mind _ ht
    by_cases c : deg G (G.src e) = 4
    · exact ⟨.inr ⟨_,low_mem.mpr ⟨hs,c⟩⟩, by simp [bundle,border,Ne.symm n]⟩
    by_cases d : deg G (G.tgt e) = 4
    · exact ⟨.inr ⟨_,low_mem.mpr ⟨ht,d⟩⟩, by simp [bundle,border,n]⟩
    exact ⟨.inl ⟨e,inner.mpr ⟨high_mem.mpr ⟨hs,by omega⟩,high_mem.mpr ⟨ht,by omega⟩,n⟩⟩,
      Finset.mem_singleton_self e⟩
  · rintro ⟨j,h⟩
    cases j with
    | inl f =>
      have q : e = f.val := Finset.mem_singleton.mp h
      rw [q]
      exact inner_mono (Finset.filter_subset _ _) f.property
    | inr s => exact (spoke R s.property h).1

theorem no_overlap (R : Region G X K) {e : E} {i j : Obj G X}
    (a : e ∈ bundle G X i) (b : e ∈ bundle G X j) : i = j := by
  have le := R.level
  have p := pair_total R ((covered R).mpr ⟨i,a⟩)
  cases i with
  | inl f =>
    have eq : e = f.val := Finset.mem_singleton.mp a
    cases j with
    | inl g => exact congrArg Sum.inl (Subtype.ext (eq.symm.trans (Finset.mem_singleton.mp b)))
    | inr t =>
      obtain ⟨hs,ht,_⟩ := inner.mp f.property
      have := (high_mem.mp hs).2
      have := (high_mem.mp ht).2
      have := (low_mem.mp t.property).2
      simp only [bundle,Sum.elim_inr,border,Finset.mem_singleton] at b
      grind
  | inr s =>
    have := (low_mem.mp s.property).2
    simp only [bundle,Sum.elim_inr,border,Finset.mem_singleton] at a
    cases j with
    | inl g =>
      have eq : e = g.val := Finset.mem_singleton.mp b
      obtain ⟨hs,ht,_⟩ := inner.mp g.property
      have := (high_mem.mp hs).2
      have := (high_mem.mp ht).2
      grind
    | inr t =>
      have := (low_mem.mp t.property).2
      simp only [bundle,Sum.elim_inr,border,Finset.mem_singleton] at b
      apply congrArg Sum.inr
      apply Subtype.ext
      grind

theorem bundle_sum (R : Region G X K) {M : Type} [AddCommMonoid M] (f : E → M) :
    ∑ e ∈ spanEdges G X, f e = ∑ j, ∑ e ∈ bundle G X j, f e := by
  have q : spanEdges G X = Finset.univ.biUnion (bundle G X) := by
    ext e
    simp [covered R]
  rw [q, Finset.sum_biUnion]
  intro i _ j _ h
  exact Finset.disjoint_left.mpr fun _ a b => h (no_overlap R a b)

end Tfb.Block
