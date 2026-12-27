import TutteFlowBoundaryPotentialSystems.TfbBonds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

variable {V W E : Type}

def folded (G : Network V E) (p : V → W) : Network W E where
  src := p ∘ G.src
  tgt := p ∘ G.tgt

theorem folded_connected {G : Network V E} [Fintype E] (p : V → W)
    (onto : Function.Surjective p) (h : EdgeConnected G 4) : EdgeConnected (folded G p) 4 := by
  rintro s ⟨a,ha⟩ ⟨b,hb⟩
  obtain ⟨u,rfl⟩ := onto a
  obtain ⟨v,rfl⟩ := onto b
  exact h (s ∘ p) ⟨u,ha⟩ ⟨v,hb⟩

section Pullback
variable [Fintype V] [DecidableEq W]

def pullShore (p : V → W) (S : Finset W) : Finset V :=
  Finset.univ.filter (fun v => p v ∈ S)

theorem mem_pull (p : V → W) (S : Finset W) (v : V) :
    v ∈ pullShore p S ↔ p v ∈ S := by simp [pullShore]

theorem pull_linked (G : Network V E) (p : V → W) (onto : Function.Surjective p)
    (fib : ∀ w, Linked G (pullShore p {w})) (S : Finset W)
    (h : Linked (folded G p) S) : Linked G (pullShore p S) := by
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨x,rfl⟩ := onto a
  refine ⟨⟨x, (mem_pull _ _ _).mpr ha⟩, ?_⟩
  intro T ht u hu v hv
  have eq (i : V) (hi : i ∈ pullShore p S) : p i ∈ T.image p ↔ i ∈ T := by
    constructor
    · intro him
      obtain ⟨j,hj,hij⟩ := Finset.mem_image.mp him
      have localConst := (fib (p i)).2 T (by
        intro e he hf
        simp only [mem_pull, Finset.mem_singleton] at he hf
        exact ht e ((mem_pull _ _ _).mpr (he ▸ (mem_pull _ _ _).mp hi : p (G.src e) ∈ S))
          ((mem_pull _ _ _).mpr (hf ▸ (mem_pull _ _ _).mp hi : p (G.tgt e) ∈ S)))
      exact (localConst j (by simp [mem_pull,hij]) i (by simp [mem_pull])).mp hj
    · exact Finset.mem_image_of_mem p
  have step : ∀ e, (folded G p).src e ∈ S → (folded G p).tgt e ∈ S →
      ((folded G p).src e ∈ T.image p ↔ (folded G p).tgt e ∈ T.image p) := by
    intro e he hf
    have a' : G.src e ∈ pullShore p S := (mem_pull _ _ _).mpr he
    have b' : G.tgt e ∈ pullShore p S := (mem_pull _ _ _).mpr hf
    exact (eq _ a').trans ((ht e a' b').trans (eq _ b').symm)
  exact (eq _ hu).symm.trans ((h.2 _ step _ ((mem_pull _ _ _).mp hu)
    _ ((mem_pull _ _ _).mp hv)).trans (eq _ hv))

variable [DecidableEq V] [Fintype E]

theorem pull_rim (G : Network V E) (p : V → W) (S : Finset W) :
    rim G (pullShore p S) = rim (folded G p) S := by
  ext e
  rw [rim, rim, Finset.mem_filter, Finset.mem_filter, mem_pull, mem_pull]
  rfl

theorem pull_contact (G : Network V E) (p : V → W) (A B : Finset W) :
    contact G (pullShore p A) (pullShore p B) = contact (folded G p) A B := by
  ext e
  rw [contact, contact, Finset.mem_filter, Finset.mem_filter]
  simp only [mem_pull]
  rfl

theorem pull_span (G : Network V E) (p : V → W) (S : Finset W) :
    spanEdges (folded G p) S ⊆ spanEdges G (pullShore p S) := by
  intro e he
  rw [spanEdges, Finset.mem_filter] at he
  rw [spanEdges, Finset.mem_filter, mem_pull, mem_pull]
  exact ⟨he.1, he.2.1, he.2.2.1, fun eq => he.2.2.2 (congrArg p eq)⟩

theorem pull_bond [Fintype W] {G : Network V E} (p : V → W) (onto : Function.Surjective p)
    (fib : ∀ w, Linked G (pullShore p {w})) 
    {S : Finset W} (hs : EssentialBond (folded G p) S) : EssentialBond G (pullShore p S) := by
  have flip : (pullShore p S)ᶜ = pullShore p Sᶜ := by
    ext v
    simp [mem_pull]
  refine ⟨⟨hs.1.1.mono (pull_span G p S), ?_⟩, pull_linked G p onto fib _ hs.2.1, ?_⟩
  · rw [flip]
    exact hs.1.2.mono (pull_span G p Sᶜ)
  · rw [flip]
    exact pull_linked G p onto fib _ hs.2.2

theorem folded_gap [Fintype W] {G : Network V E} (p : V → W) (onto : Function.Surjective p)
    (fib : ∀ w, Linked G (pullShore p {w})) {l k : ℕ} (h : Gap G l k) :
    Gap (folded G p) l k := by
  intro S hs
  rw [← pull_rim]
  exact h _ (pull_bond p onto fib hs)

theorem folded_budget {G : Network V E} (p : V → W) (onto : Function.Surjective p)
    (fib : ∀ w, Linked G (pullShore p {w})) {n : ℤ} (hb : Budget G n) :
    Budget (folded G p) n := by
  intro I S conn dis w valid
  refine hb I (fun i => pullShore p (S i)) (fun i => pull_linked G p onto fib _ (conn i)) ?_ w ?_
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hi hj
    exact Finset.disjoint_left.mp (dis i j hij) ((mem_pull _ _ _).mp hi) ((mem_pull _ _ _).mp hj)
  · intro e
    rcases valid e with h | ⟨i,j,hij,hi,hj,hc,he⟩
    · exact Or.inl h
    · refine Or.inr ⟨i,j,hij,(mem_pull _ _ _).mpr hi,(mem_pull _ _ _).mpr hj,?_,?_⟩
      · rwa [pull_contact]
      · rwa [pull_rim, pull_rim]

end Pullback

variable [DecidableEq V]

abbrev Kept (X : Finset V) (a : V) := {v : V // v ∉ X ∨ v = a}

def foldTo (X : Finset V) (a : V) (v : V) : Kept X a :=
  if hv : v ∈ X then ⟨a,Or.inr rfl⟩ else ⟨v,Or.inl hv⟩

theorem fold_onto (X : Finset V) (a : V) : Function.Surjective (foldTo X a) := by
  intro w
  refine ⟨w.val, Subtype.ext ?_⟩
  by_cases h : w.val ∈ X
  · simp [foldTo, h, (w.property.resolve_left (not_not.mpr h)).symm]
  · simp [foldTo, h]

theorem fold_agree {X : Finset V} (a : V) {u v : V} (hu : u ∈ X) (hv : v ∈ X) :
    foldTo X a u = foldTo X a v := by simp [foldTo, hu, hv]

theorem fold_single {X : Finset V} {a : V} (ha : a ∈ X) {v : V} (hv : v ∉ X) (u : V) :
    foldTo X a u = foldTo X a v ↔ u = v := by
  by_cases hu : u ∈ X
  · have av : a ≠ v := fun e => hv (e ▸ ha)
    have uv : u ≠ v := fun e => hv (e ▸ hu)
    simp [foldTo, hu, hv, av, uv]
  · simp [foldTo, hu, hv]

theorem fold_smaller [Fintype V] {X : Finset V} (a : V) (hx : 1 < X.card) :
    Fintype.card (Kept X a) < Fintype.card V := by
  obtain ⟨u,hu,v,hv,hn⟩ := Finset.one_lt_card.mp hx
  exact Fintype.card_lt_of_surjective_not_injective _ (fold_onto X a)
    (fun inj => hn (inj (fold_agree a hu hv)))

theorem fold_fibers [Fintype V] {G : Network V E} {X : Finset V} {a : V}
    (ha : a ∈ X) (h : Linked G X) : ∀ w, Linked G (pullShore (foldTo X a) {w}) := by
  intro w
  obtain ⟨v,rfl⟩ := fold_onto X a w
  by_cases hv : v ∈ X
  · have eq : pullShore (foldTo X a) {foldTo X a v} = X := by
      ext u
      rw [mem_pull, Finset.mem_singleton]
      constructor
      · intro he
        by_contra hu
        have vu := (fold_single ha hu v).mp he.symm
        exact hu (vu ▸ hv)
      · exact fun hu => fold_agree a hu hv
    rwa [eq]
  · have eq : pullShore (foldTo X a) {foldTo X a v} = {v} := by
      ext u
      rw [mem_pull, Finset.mem_singleton, Finset.mem_singleton, fold_single ha hv]
    rw [eq]
    exact linked_one G v

end Tfb

