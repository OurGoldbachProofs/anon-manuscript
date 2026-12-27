import TuzaTriangleTransversal.TttChains

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {X E : Type} [DecidableEq X] {P : X → Prop} {r : X → Finset E}

def Simplex (P : X → Prop) (r : X → Finset E) (s : Finset X) : Prop :=
  (∀ x ∈ s, P x) ∧ (s : Set X).PairwiseDisjoint r

omit [DecidableEq X] in
theorem Simplex.sub {s t : Finset X} (h : Simplex P r s) (hs : t ⊆ s) :
    Simplex P r t :=
  ⟨fun _ ht => h.1 _ (hs ht),fun _ hi _ hj => h.2 (hs hi) (hs hj)⟩

theorem Simplex.add {s : Finset X} (h : Simplex P r s) {x : X} (hp : P x)
    (hx : ∀ y ∈ s, x ≠ y → Disjoint (r x) (r y)) : Simplex P r (insert x s) := by
  constructor
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h'
    · exact hp
    · exact h.1 i h'
  · intro i hi j hj hn
    rcases Finset.mem_insert.mp hi with rfl|a <;> rcases Finset.mem_insert.mp hj with rfl|b
    · contradiction
    · exact hx _ b hn
    · exact (hx _ a hn.symm).symm
    · exact h.2 a b hn

def Reservoir (P : X → Prop) (r : X → Finset E) (n : ℕ) (M : X → Prop) : Prop :=
  (∀ x, M x → P x) ∧
  (∀ x, M x → ∀ y, M y → x ≠ y → Disjoint (r x) (r y)) ∧
  ∀ s, Simplex P r s → s.card ≤ n →
    ∃ x, M x ∧ ∀ y ∈ s, x ≠ y → Disjoint (r x) (r y)

def Raised (P : X → Prop) (r : X → Finset E) (M : X → Prop) (s t : Finset X) : Prop :=
  Simplex P r t ∧ t.card = s.card + 1 ∧ ∀ y ∈ t, y ∈ s ∨ M y

theorem graded_contraction {M : X → Prop} (n : ℕ) (h : Reservoir P r n M) :
    ∃ K L : BinaryChain X →ₗ[ZMod 2] BinaryChain X, ∀ s, Simplex P r s → s.card = n →
      Spanned (Raised P r M s) (K (atom s)) ∧
      boundary (K (atom s)) + L (boundary (atom s)) = atom s := by
  induction n with
  | zero =>
    obtain ⟨x,hx,_⟩ := h.2.2 ∅ (by simp [Simplex]) le_rfl
    refine ⟨cone x,0,?_⟩
    intro s _ hs
    rw [Finset.card_eq_zero.mp hs,cone_atom,ite_eq_right (Finset.notMem_empty _)]
    refine ⟨span_atom ?_,?_⟩
    · simp [Raised,Simplex,h.1 x hx,hx]
    · rw [boundary_insert (Finset.notMem_empty _),boundary_empty,map_zero]
      simp
  | succ n ih =>
    obtain ⟨L,N,prev⟩ := ih ⟨h.1,h.2.1,fun s hs e => h.2.2 s hs (by omega)⟩
    have step : ∀ s, Simplex P r s → s.card = n + 1 →
        ∃ z, Spanned (Raised P r M s) z ∧ boundary z + L (boundary (atom s)) = atom s := by
      intro s hs e
      obtain ⟨x,hx,hd⟩ := h.2.2 s hs e.le
      let y := L (boundary (atom s))
      have shape : Spanned (fun t => Simplex P r t ∧ t.card = s.card ∧
          ∀ a ∈ t, a ∈ s ∨ M a) (atom s + y) := by
        refine (span_atom ⟨hs,rfl,fun _ hi => .inl hi⟩).plus ?_
        unfold y
        rw [boundary_atom,map_sum]
        apply span_sum
        intro i hi
        have ei : (s.erase i).card = n := by rw [Finset.card_erase_of_mem hi,e]; omega
        apply (prev _ (hs.sub (Finset.erase_subset i s)) ei).1.weaken
        rintro t ⟨ht,et,hmt⟩
        refine ⟨ht,by omega,fun a ha => ?_⟩
        exact (hmt a ha).imp_left (fun he => (Finset.mem_erase.mp he).2)
      have cycle : boundary y = boundary (atom s) := by
        have hz : Spanned (fun t => Simplex P r t ∧ t.card = n) (boundary (atom s)) := by
          rw [boundary_atom]
          apply span_sum
          intro i hi
          exact span_atom ⟨hs.sub (Finset.erase_subset ..),by
            rw [Finset.card_erase_of_mem hi,e]; omega⟩
        have he := hz.eq_on (boundary.comp L + N.comp boundary) LinearMap.id
          (fun t ht => (prev t ht.1 ht.2).2)
        simpa only [LinearMap.add_apply,LinearMap.comp_apply,twice_atom,map_zero,
          add_zero,LinearMap.id_apply] using he
      refine ⟨cone x (atom s + y),shape.map _ ?_,?_⟩
      · rintro t ⟨ht,et,hm⟩
        rw [cone_atom]
        split
        · exact span_zero
        · rename_i hn
          refine span_atom ⟨ht.add (h.1 x hx) ?_,by rw [Finset.card_insert_of_notMem hn,et],?_⟩
          · intro b hb nb
            exact (hm b hb).elim (fun hs' => hd b hs' nb) (fun h' => h.2.1 x hx b h' nb)
          · intro b hb
            rcases Finset.mem_insert.mp hb with rfl|hb
            · exact .inr hx
            · exact hm b hb
      · have he := cone_identity x (atom s + y)
        rw [map_add boundary (atom s) y,cycle,cancelChain,map_zero,add_zero] at he
        change _ + y = _
        rw [he,add_assoc,cancelChain,add_zero]
    choose! z hz using step
    exact ⟨liftChain z,L,fun s hs e => by rw [lift_atom]; exact hz s hs e⟩

theorem fill_cycle {M : X → Prop} {n : ℕ} (h : Reservoir P r n M) {c : BinaryChain X}
    (hs : Spanned (fun s => Simplex P r s ∧ s.card = n) c) (hc : boundary c = 0) :
    ∃ d, Spanned (fun s => Simplex P r s ∧ s.card = n + 1) d ∧ boundary d = c := by
  obtain ⟨K,L,hK⟩ := graded_contraction n h
  refine ⟨K c,hs.map _ ?_,?_⟩
  · rintro s ⟨hp,e⟩
    exact (hK s hp e).1.weaken (fun _ ht => ⟨ht.1,ht.2.1.trans (by rw [e])⟩)
  · have h' := hs.eq_on (boundary.comp K + L.comp boundary) LinearMap.id
      (fun s hh => (hK s hh.1 hh.2).2)
    simpa only [LinearMap.add_apply,LinearMap.comp_apply,hc,map_zero,add_zero,
      LinearMap.id_apply] using h'

end TuzaTriangleTransversal
