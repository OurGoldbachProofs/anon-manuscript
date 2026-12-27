import TuzaTriangleTransversal.TttSmall
import TuzaTriangleTransversal.TttClasses

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {V : Type} [DecidableEq V] {F : Family (Edge V)}
variable {v a b c d : V}

def Reducible (F : Family (Edge V)) : Prop :=
  ∃ P ⊆ F, Packs P ∧ P.Nonempty ∧ ∃ C : Finset (Edge V), C.card ≤ 2*P.card ∧
    rest F C ⊆ rest F (supp P)

def Thick (F : Family (Edge V)) : Prop :=
  ∀ v a, s(v,a) ∈ supp F → ∀ b, ∃ c, c ≠ b ∧ face v a c ∈ F

def FanPair (F : Family (Edge V)) (v a b c d : V) : Prop :=
  face v a b ∈ F ∧ face v c d ∈ F ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

theorem reduce_one {t C : Finset (Edge V)} (ht : t ∈ F) (hc : C.card ≤ 2)
    (h : ∀ u ∈ F, Disjoint u C → Disjoint u t) : Reducible F := by
  refine ⟨{t},Finset.singleton_subset_iff.mpr ht,by simp [Packs],by simp,C,by simpa,?_⟩
  intro u hu
  obtain ⟨k,d⟩ := mem_rest.mp hu
  exact mem_rest.mpr ⟨k,by simpa [supp] using h u k d⟩

theorem thick_of_irreducible (hf : Triangles F) (hn : ¬ Reducible F) : Thick F := by
  intro v a e b
  obtain ⟨t,ht,he⟩ := mem_supp.mp e
  obtain ⟨x,h₁,h₂,h₃,rfl⟩ := orient (hf _ ht) he
  by_contra! h
  have xb : x = b := Classical.byContradiction fun h' => h _ h' ht
  subst b
  apply hn
  refine reduce_one ht (show ({s(v,x),s(a,x)} : Finset _).card ≤ 2 from Finset.card_le_two) ?_
  intro u hu hd
  refine Finset.disjoint_left.mpr fun i hi hk => ?_
  rcases mem_face.mp hk with rfl|rfl|rfl
  · obtain ⟨y,_,_,_,rfl⟩ := orient (hf _ hu) hi
    by_cases k : y = x
    · subst y
      exact Finset.disjoint_left.mp hd (show s(v,x) ∈ face v a x by simp [face]) (by simp)
    exact h _ k hu
  · exact Finset.disjoint_left.mp hd hi (by simp)
  · exact Finset.disjoint_left.mp hd hi (by simp)

theorem valid_face (hf : Triangles F) (ht : face v a b ∈ F) :
    v ≠ a ∧ v ≠ b ∧ a ≠ b := by
  have h := hf.clean
  exact ⟨fun k => h _ (part_supp ht (show s(v,a) ∈ _ by simp [face]))
      (Sym2.mk_isDiag_iff.mpr k),
    fun k => h _ (part_supp ht (show s(v,b) ∈ _ by simp [face])) (Sym2.mk_isDiag_iff.mpr k),
    fun k => h _ (part_supp ht (show s(a,b) ∈ _ by simp [face])) (Sym2.mk_isDiag_iff.mpr k)⟩

theorem fan_disjoint (hf : Triangles F) (p : FanPair F v a b c d) :
    Disjoint (face v a b) (face v c d) := by
  obtain ⟨u,w,h₁,h₂,h₃,h₄⟩ := p
  have := valid_face hf u
  have := valid_face hf w
  rw [Finset.disjoint_left]
  intro e he he'
  rcases mem_face.mp he with rfl|rfl|rfl <;> simp only [mem_face,Sym2.eq_iff] at he' <;> grind

theorem fan_pair (hf : Triangles F) (hn : ¬ Reducible F) (he : s(v,a) ∈ supp F) :
    ∃ i j k l, FanPair F v i j k l := by
  have thick := thick_of_irreducible hf hn
  obtain ⟨b,_,ht⟩ := thick v a he a
  have hvb : s(v,b) ∈ supp F := part_supp ht (by simp [face])
  obtain ⟨c,hcb,hc⟩ := thick v a he b
  obtain ⟨d,hda,hd⟩ := thick v b hvb a
  have hab := (valid_face hf ht).2.2
  by_contra! bad
  have eq : ∀ x y, x ≠ b → face v a x ∈ F → y ≠ a → face v b y ∈ F → x = y := by
    intro x y hx h₁ hy h₂
    by_contra h
    exact bad a x b y ⟨h₁,h₂,hab,hy.symm,hx,h⟩
  have e := eq c d hcb hc hda hd
  subst d
  apply hn
  refine reduce_one ht (show ({s(a,b),s(v,c)} : Finset _).card ≤ 2 from Finset.card_le_two) ?_
  intro u hu ds
  have hno : s(v,c) ∉ u := fun k => Finset.disjoint_left.mp ds k (by simp)
  have hab' : s(a,b) ∉ u := fun k => Finset.disjoint_left.mp ds k (by simp)
  refine Finset.disjoint_left.mpr fun i hi hk => ?_
  rcases mem_face.mp hk with rfl|rfl|rfl
  · obtain ⟨x,_,_,_,rfl⟩ := orient (hf _ hu) hi
    have hxb : x ≠ b := fun k => hab' (by simp [face,k])
    exact hno (by rw [eq x c hxb hu hda hd]; simp [face])
  · obtain ⟨x,_,_,_,rfl⟩ := orient (hf _ hu) hi
    have hxa : x ≠ a := fun k => hab' (by simp [face,k])
    exact hno (by rw [← eq c x hcb hc hxa hu]; simp [face])
  · exact hab' hi

variable [Fintype V]

noncomputable def activeVertices (F : Family (Edge V)) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∃ a, s(v,a) ∈ supp F)

def near (F : Family (Edge V)) (v : V) : Finset V :=
  Finset.univ.filter (fun a => s(v,a) ∈ supp F)

theorem mem_active : v ∈ activeVertices F ↔ ∃ a, s(v,a) ∈ supp F := by
  classical
  simp [activeVertices]

theorem mem_near : a ∈ near F v ↔ s(v,a) ∈ supp F := by simp [near]

theorem fan_full (hf : Triangles F) (hn : ¬ Reducible F)
    (p : FanPair F v a b c d) : ∃ x ∈ near F v, x ∉ ({a,b,c,d} : Finset V) := by
  by_contra! h
  apply hn
  have hd := fan_disjoint hf p
  obtain ⟨ht,hu,hac,had,hbc,hbd⟩ := p
  have ne : face v a b ≠ face v c d := fun k =>
    Finset.disjoint_left.mp hd (show s(v,a) ∈ _ by simp [face]) (by rw [← k]; simp [face])
  let P : Family (Edge V) := {face v a b,face v c d}
  let C : Finset (Edge V) := {s(a,b),s(c,d),s(v,a),s(v,b)}
  have pack : Packs P := by
    apply Packs.add (by simp [Packs])
    simpa [supp] using hd
  refine ⟨P,by simp [P,Finset.insert_subset_iff,ht,hu],pack,by simp [P],C,?_,?_⟩
  · rw [show P.card = 2 from Finset.card_pair ne]
    exact Finset.card_le_four
  intro t ht'
  obtain ⟨htF,ds⟩ := mem_rest.mp ht'
  have no : ∀ i, i ∈ C → i ∉ t := fun i hi h' => Finset.disjoint_left.mp ds h' hi
  have no' : s(v,c) ∉ t ∧ s(v,d) ∉ t := by
    constructor
    · intro he
      obtain ⟨x,_,_,hcx,rfl⟩ := orient (hf _ htF) he
      have hx := h x (mem_near.mpr (part_supp htF (by simp [face])))
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with i|i|i|i <;> subst x
      · exact no s(v,a) (by simp [C]) (by simp [face])
      · exact no s(v,b) (by simp [C]) (by simp [face])
      · contradiction
      · exact no s(c,d) (by simp [C]) (by simp [face])
    · intro he
      obtain ⟨x,_,_,hdx,rfl⟩ := orient (hf _ htF) he
      have hx := h x (mem_near.mpr (part_supp htF (by simp [face])))
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with i|i|i|i <;> subst x
      · exact no s(v,a) (by simp [C]) (by simp [face])
      · exact no s(v,b) (by simp [C]) (by simp [face])
      · exact no s(c,d) (by simp [C]) (by rw [Sym2.eq_swap]; simp [face])
      · contradiction
  refine mem_rest.mpr ⟨htF,Finset.disjoint_left.mpr fun i hi hi' => ?_⟩
  simp only [P,supp,Finset.mem_biUnion,Finset.mem_insert,Finset.mem_singleton,id_eq] at hi'
  obtain ⟨w,hw,hiw⟩ := hi'
  rcases hw with rfl|rfl <;> rcases mem_face.mp hiw with rfl|rfl|rfl
  all_goals first | exact no'.1 hi | exact no'.2 hi | exact no _ (by simp [C]) hi

theorem five_neighbors (hf : Triangles F) (hn : ¬ Reducible F)
    (hv : v ∈ activeVertices F) : 5 ≤ (near F v).card := by
  obtain ⟨x,hx⟩ := mem_active.mp hv
  obtain ⟨i,j,k,l,hp⟩ := fan_pair hf hn hx
  obtain ⟨z,hz,ho⟩ := fan_full hf hn hp
  obtain ⟨ht,hu,h₁,h₂,h₃,h₄⟩ := hp
  have hij := (valid_face hf ht).2.2
  have hkl := (valid_face hf hu).2.2
  have sub : insert z ({i,j,k,l} : Finset V) ⊆ near F v := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_near]
    exact ⟨mem_near.mp hz,part_supp ht (by simp [face]),part_supp ht (by simp [face]),
      part_supp hu (by simp [face]),part_supp hu (by simp [face])⟩
  have := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem ho] at this
  simpa [hij,hkl,h₁,h₂,h₃,h₄] using this


theorem active_neighbor (hx : a ∈ near F v) : a ∈ activeVertices F :=
  mem_active.mpr ⟨v,by rw [Sym2.eq_swap]; exact mem_near.mp hx⟩

omit [Fintype V] in
theorem reduction_step (hf : Triangles F) (hr : Reducible F)
    (ih : ∀ H ⊂ F, (∃ C, H = rest F C) → tau H ≤ 2*nu H) :
    tau F ≤ 2*nu F := by
  obtain ⟨P,sp,pp,⟨t,ht⟩,C,hc,sub⟩ := hr
  have ss : rest F C ⊂ F := by
    refine (Finset.ssubset_iff_of_subset (rest_sub ..)).mpr ⟨t,sp ht,?_⟩
    intro h
    exact (hf.sub sp).proper.self _ ht (mem_rest.mp (sub h)).2
  obtain ⟨Q,sq,pq,eq⟩ := maximum (rest F C)
  have := add_le hf.proper sp pp (sq.trans sub) pq
  have := cut_le hf.proper C
  have := ih _ ss ⟨C,rfl⟩
  omega

theorem four_degenerate_family {G : SimpleGraph V} (hg : Degenerate G 4)
    (hs : F ⊆ graphFamily G) : tau F ≤ 2*nu F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|⟨t,ht⟩
    · exact (cover_le (show Hits (∅ : Finset (Edge V)) ∅ by simp [Hits])).trans (by simp)
    have hf := (graph_tri G).sub hs
    apply reduction_step hf _ (fun H ss _ => ih _ ss (ss.1.trans hs))
    by_contra hn
    obtain ⟨x,y,z,_,_,_,rfl⟩ := hf _ ht
    have hx : x ∈ activeVertices F := mem_active.mpr ⟨y,part_supp ht (by simp [face])⟩
    obtain ⟨v,hv,D,hd,h⟩ := hg (activeVertices F) ⟨x,hx⟩
    have sub : near F v ⊆ D := by
      intro a ha
      apply h _ (active_neighbor ha)
      obtain ⟨u,hu,he⟩ := mem_supp.mp (mem_near.mp ha)
      classical
      have he' : s(v,a) ∈ G.edgeFinset := (mem_faces.mp (hs hu)).1 he
      simpa using he'
    have := five_neighbors hf hn hv
    have := Finset.card_le_card sub
    omega

theorem four_degenerate {G : SimpleGraph V} (h : Degenerate G 4) :
    tau (graphFamily G) ≤ 2*nu (graphFamily G) :=
  four_degenerate_family h (Finset.Subset.refl _)

end TuzaTriangleTransversal
