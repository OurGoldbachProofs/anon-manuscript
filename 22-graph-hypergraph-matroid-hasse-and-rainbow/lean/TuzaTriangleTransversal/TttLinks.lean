import TuzaTriangleTransversal.TttPeeling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {V : Type} [DecidableEq V] {F : Family (Edge V)}
variable {x y a b c d : V}

theorem four_faces {t u v w : Finset (Edge V)} (hf : Triangles F)
    (ht : t ∈ F) (hu : u ∈ F) (hv : v ∈ F) (hw : w ∈ F)
    (h₁ : Disjoint t u) (h₂ : Disjoint t v) (h₃ : Disjoint t w)
    (h₄ : Disjoint u v) (h₅ : Disjoint u w) (h₆ : Disjoint v w) : 4 ≤ nu F := by
  have ne : ∀ i ∈ F, ∀ j, Disjoint i j → i ≠ j := by
    intro i hi j hd e
    obtain ⟨z,hz⟩ := hf.proper i hi
    exact Finset.disjoint_left.mp hd hz (e ▸ hz)
  have hp : Packs ({t,u,v,w} : Family _) := by
    apply Packs.add
    · apply Packs.add
      · apply Packs.add (by simp [Packs])
        simpa [supp] using h₆
      · simpa [supp] using And.intro h₄ h₅
    · simpa [supp] using And.intro h₁ (And.intro h₂ h₃)
  have hs : ({t,u,v,w} : Family _) ⊆ F := by simp [Finset.insert_subset_iff,ht,hu,hv,hw]
  simpa [ne _ ht _ h₁,ne _ ht _ h₂,ne _ ht _ h₃,ne _ hu _ h₄,
    ne _ hu _ h₅,ne _ hv _ h₆] using pack_le hs hp

theorem separated_centers (hx : face x a b ∈ F) (hy : face y c d ∈ F)
    (ne : x ≠ y) (gap : s(x,y) ∉ supp F) (ho : s(c,d) ≠ s(a,b)) :
    Disjoint (face x a b) (face y c d) := by
  have nx : x ≠ c := fun k => gap (part_supp hy (by rw [Sym2.eq_swap,k]; simp [face]))
  have nx' : x ≠ d := fun k => gap (part_supp hy (by rw [Sym2.eq_swap,k]; simp [face]))
  have ny : y ≠ a := fun k => gap (part_supp hx (by rw [k]; simp [face]))
  have ny' : y ≠ b := fun k => gap (part_supp hx (by rw [k]; simp [face]))
  rw [Finset.disjoint_left]
  intro i hi hi'
  rcases mem_face.mp hi with rfl|rfl|rfl <;> simp only [mem_face,Sym2.eq_iff] at hi' <;>
    simp only [ne_eq,Sym2.eq_iff] at ho <;> grind

theorem star_test (D : Finset V) (hc : 5 ≤ D.card) (J : V → V → Prop)
    (h : ∀ v ∈ D, ∃ w, J v w)
    (meet : ∀ i j k l, J i j → J k l → i = k ∨ i = l ∨ j = k ∨ j = l)
    (z p q : V) (hp : J z p) (hq : J z q) (hne : p ≠ q) :
    ∀ i j, J i j → i = z ∨ j = z := by
  intro i j hij
  by_contra! no
  obtain ⟨u,hu,ho⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({z,i,j} : Finset V).card < D.card from Finset.card_le_three.trans_lt (by omega))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ho
  obtain ⟨w,hw⟩ := h u hu
  have := meet u w i j hw hij
  have := meet u w z p hw hp
  have := meet u w z q hw hq
  grind

theorem avoid_one_base (hf : Triangles F) (hn : ¬ Reducible F)
    (p : FanPair F x a b c d) {v : V} (hv : s(y,v) ∈ supp F) :
    ∃ w, face y v w ∈ F ∧ s(v,w) ≠ s(a,b) ∧ s(v,w) ≠ s(c,d) := by
  obtain ⟨t,_,h₁⟩ := thick_of_irreducible hf hn y v hv v
  obtain ⟨u,hne,h₂⟩ := thick_of_irreducible hf hn y v hv t
  obtain ⟨_,_,ha,hb,hc,hd⟩ := p
  by_cases k : s(v,t) = s(a,b) ∨ s(v,t) = s(c,d)
  · refine ⟨u,h₂,?_⟩
    simp only [ne_eq,Sym2.eq_iff] at k ⊢
    grind
  · exact ⟨t,h₁,not_or.mp k⟩

variable [Fintype V]

theorem failed_link (hf : Triangles F) (hn : ¬ Reducible F) (hc : nu F ≤ 3)
    (hy : y ∈ activeVertices F) (ne : x ≠ y) (gap : s(x,y) ∉ supp F)
    (p : FanPair F x a b c d) :
    ∃ z ∈ near F y, z ∉ ({a,b,c,d} : Finset V) ∧
      (∀ i ∈ near F y, i ≠ z → face y i z ∈ F) ∧
      (∀ i j, face y i j ∈ F → i ≠ z → j ≠ z → s(i,j) = s(a,b) ∨ s(i,j) = s(c,d)) ∧
      near F y = {z,a,b,c,d} := by
  let J := fun i j => face y i j ∈ F ∧ s(i,j) ≠ s(a,b) ∧ s(i,j) ≠ s(c,d)
  have hJ : ∀ i ∈ near F y, ∃ j, J i j :=
    fun _ hi => avoid_one_base hf hn p (mem_near.mp hi)
  have meet : ∀ i j k l, J i j → J k l → i = k ∨ i = l ∨ j = k ∨ j = l := by
    rintro i j k l ⟨hi,hi₁,hi₂⟩ ⟨hk,hk₁,hk₂⟩
    by_contra! ho
    have := four_faces hf p.1 p.2.1 hi hk (fan_disjoint hf p)
      (separated_centers p.1 hi ne gap hi₁) (separated_centers p.1 hk ne gap hk₁)
      (separated_centers p.2.1 hi ne gap hi₂) (separated_centers p.2.1 hk ne gap hk₂)
      (fan_disjoint hf ⟨hi,hk,ho⟩)
    omega
  have hi := five_neighbors hf hn hy
  obtain ⟨z,hz,hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,b,c,d} : Finset V).card < (near F y).card from
      Finset.card_le_four.trans_lt (by omega))
  have outside : ∀ u, s(z,u) ≠ s(a,b) ∧ s(z,u) ≠ s(c,d) := by
    intro u
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz'
    simp only [ne_eq,Sym2.eq_iff]
    grind
  obtain ⟨u,hu⟩ := hJ z hz
  obtain ⟨w,hwu,hw⟩ := thick_of_irreducible hf hn y z (mem_near.mp hz) u
  have star := star_test _ hi J hJ meet z w u ⟨hw,outside _⟩ hu hwu
  have leaf : ∀ i ∈ near F y, i ≠ z → face y i z ∈ F := by
    intro i he he'
    obtain ⟨j,hj⟩ := hJ _ he
    rw [← (star i j hj).resolve_left he']
    exact hj.1
  have bad : ∀ i j, face y i j ∈ F → i ≠ z → j ≠ z →
      s(i,j) = s(a,b) ∨ s(i,j) = s(c,d) := by
    intro i j h h₁ h₂
    by_contra! ho
    exact (star i j ⟨h,ho⟩).elim h₁ h₂
  refine ⟨z,hz,hz',leaf,bad,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro i h
    by_cases e : i = z
    · simp [e]
    obtain ⟨j,hj,he⟩ := thick_of_irreducible hf hn y i (mem_near.mp h) z
    have k := bad _ _ he e hj
    simp only [Sym2.eq_iff] at k
    simp only [Finset.mem_insert,Finset.mem_singleton]
    grind
  · have := Finset.card_insert_le z ({a,b,c,d} : Finset V)
    have : ({a,b,c,d} : Finset V).card ≤ 4 := Finset.card_le_four
    omega


theorem same_feet (hf : Triangles F) (hn : ¬ Reducible F) (hc : nu F ≤ 3)
    (hy : y ∈ activeVertices F) (ne : x ≠ y) (gap : s(x,y) ∉ supp F)
    (p : FanPair F x a b c d) {i j k l : V} (p' : FanPair F x i j k l) :
    k ∈ ({a,b,c,d} : Finset V) := by
  obtain ⟨z,hz,hz',_,bad,eq⟩ := failed_link hf hn hc hy ne gap p
  obtain ⟨w,hw,hw',leaf,_,eq'⟩ := failed_link hf hn hc hy ne gap p'
  have e : z = w := by
    by_contra no
    let S := near F y \ {z,w}
    have hi := five_neighbors hf hn hy
    have lo : 3 ≤ S.card := by
      have h := Finset.le_card_sdiff ({z,w} : Finset V) (near F y)
      have : ({z,w} : Finset V).card ≤ 2 := Finset.card_le_two
      unfold S
      omega
    let f := fun u => s(u,w)
    have inj : Function.Injective f := by
      intro u v huv
      simp only [f,Sym2.eq_iff] at huv
      grind
    have ss : S.image f ⊆ {s(a,b),s(c,d)} := by
      intro g hg
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hg
      simp only [S,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,not_or] at hu
      exact Finset.mem_insert.mpr ((bad _ _ (leaf _ hu.1 hu.2.2) hu.2.1 (Ne.symm no)).imp_right
        Finset.mem_singleton.mpr)
    have h := (Finset.card_le_card ss).trans Finset.card_le_two
    rw [Finset.card_image_of_injective _ inj] at h
    omega
  have km : k ∈ near F y := by rw [eq']; simp
  rw [eq] at km
  exact (Finset.mem_insert.mp km).resolve_left fun h => hw' (by rw [← e,← h]; simp)

theorem active_clique (hf : Triangles F) (hn : ¬ Reducible F) (hc : nu F ≤ 3)
    (hx : x ∈ activeVertices F) (hy : y ∈ activeVertices F) (ne : x ≠ y) :
    s(x,y) ∈ supp F := by
  by_contra gap
  obtain ⟨a₀,ha₀⟩ := mem_active.mp hx
  obtain ⟨a,b,c,d,p⟩ := fan_pair hf hn ha₀
  obtain ⟨k,hk,out⟩ := fan_full hf hn p
  obtain ⟨l,_,ht⟩ := thick_of_irreducible hf hn x k (mem_near.mp hk) k
  apply out
  have h : ∀ {i j k l}, FanPair F x i j k l → k ∈ ({a,b,c,d} : Finset V) := same_feet hf hn hc hy ne gap p
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at out
  obtain ⟨ha,hb,h₁,h₂,h₃,h₄⟩ := p
  by_cases he : a = l ∨ b = l
  · exact h (show FanPair F x c d k l from ⟨hb,ht,by grind,by grind,by grind,by grind⟩)
  · exact h (show FanPair F x a b k l from ⟨ha,ht,by grind,by grind,by grind,by grind⟩)


def FaceClosed (F : Family (Edge V)) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    s(i,j) ∈ supp F → s(i,k) ∈ supp F → s(j,k) ∈ supp F → face i j k ∈ F

omit [Fintype V] in
theorem FaceClosed.rest_closed (h : FaceClosed F) (C : Finset (Edge V)) :
    FaceClosed (rest F C) := by
  intro i j k hij hik hjk a b c
  have sub := supp_mono (rest_sub F C)
  refine mem_rest.mpr ⟨h _ _ _ hij hik hjk (sub a) (sub b) (sub c),?_⟩
  exact (rest_disj (Finset.Subset.refl (rest F C))).symm.mono_left
    (by simp [face,Finset.insert_subset_iff,a,b,c])

omit [Fintype V] in
theorem closed_faces (E : Finset (Edge V)) : FaceClosed (faces E) := by
  have sub : supp (faces E) ⊆ E := by
    intro i hi
    obtain ⟨t,ht,he⟩ := mem_supp.mp hi
    exact (mem_faces.mp ht).1 he
  intro i j k hij hik hjk a b c
  exact mem_faces.mpr ⟨by simp [face,Finset.insert_subset_iff,sub a,sub b,sub c],
    i,j,k,hij,hik,hjk,rfl⟩

theorem force_reduction (hf : Triangles F) (hc : nu F ≤ 3) (cl : FaceClosed F)
    (h : F.Nonempty) : Reducible F := by
  by_contra hn
  obtain ⟨t,ht⟩ := h
  obtain ⟨x,u,v,_,_,_,rfl⟩ := hf _ ht
  have hxu : s(x,u) ∈ supp F := part_supp ht (by simp [face])
  obtain ⟨a,b,c,d,p⟩ := fan_pair hf hn hxu
  obtain ⟨y,hy,out⟩ := fan_full hf hn p
  have hxy : x ≠ y := fun k => hf.clean _ (mem_near.mp hy) (Sym2.mk_isDiag_iff.mpr k)
  have hd := fan_disjoint hf p
  obtain ⟨h₁,h₂,hac,had,hbc,hbd⟩ := p
  obtain ⟨hxa,hxb,hab⟩ := valid_face hf h₁
  obtain ⟨hxc,hxd,hcd⟩ := valid_face hf h₂
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at out
  obtain ⟨hya,hyb,hyc,hyd⟩ := out
  have ay := active_neighbor hy
  have aa : a ∈ activeVertices F := active_neighbor (v := x)
    (mem_near.mpr (part_supp h₁ (by simp [face])))
  have ab : b ∈ activeVertices F := active_neighbor (v := x)
    (mem_near.mpr (part_supp h₁ (by simp [face])))
  have ac : c ∈ activeVertices F := active_neighbor (v := x)
    (mem_near.mpr (part_supp h₂ (by simp [face])))
  have ad : d ∈ activeVertices F := active_neighbor (v := x)
    (mem_near.mpr (part_supp h₂ (by simp [face])))
  have h₃ := cl y a c hya hyc hac (active_clique hf hn hc ay aa hya)
    (active_clique hf hn hc ay ac hyc) (active_clique hf hn hc aa ac hac)
  have h₄ := cl y b d hyb hyd hbd (active_clique hf hn hc ay ab hyb)
    (active_clique hf hn hc ay ad hyd) (active_clique hf hn hc ab ad hbd)
  have hd' : Disjoint (face y a c) (face y b d) :=
    fan_disjoint hf ⟨h₃,h₄,hab,had,hbc.symm,hcd⟩
  have h₁₃ : Disjoint (face x a b) (face y a c) := by
    rw [face_swap a x b,face_swap a y c]
    exact fan_disjoint hf ⟨by rwa [face_swap],by rwa [face_swap],hxy,hxc,(Ne.symm hyb),hbc⟩
  have h₁₄ : Disjoint (face x a b) (face y b d) := by
    rw [face_rotate b x a,face_swap b y d]
    exact fan_disjoint hf ⟨by rwa [← face_rotate b x a],by rwa [face_swap],
      hxy,hxd,(Ne.symm hya),had⟩
  have h₂₃ : Disjoint (face x c d) (face y a c) := by
    rw [face_swap c x d,face_rotate c y a]
    exact fan_disjoint hf ⟨by rwa [face_swap],by rwa [← face_rotate c y a],
      hxy,hxa,(Ne.symm hyd),had.symm⟩
  have h₂₄ : Disjoint (face x c d) (face y b d) := by
    rw [face_rotate d x c,face_rotate d y b]
    exact fan_disjoint hf ⟨by rwa [← face_rotate d x c],
      by rwa [← face_rotate d y b],hxy,hxb,(Ne.symm hyc),hbc.symm⟩
  have := four_faces hf h₁ h₂ h₃ h₄ hd h₁₃ h₁₄ h₂₃ h₂₄ hd'
  omega

theorem packing_three (hf : Triangles F) (cl : FaceClosed F) (hc : nu F ≤ 3) :
    tau F ≤ 2*nu F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|h
    · exact (cover_le (show Hits (∅ : Finset (Edge V)) ∅ by simp [Hits])).trans (by simp)
    apply reduction_step hf (force_reduction hf hc cl h)
    rintro H hs ⟨C,rfl⟩
    apply ih _ hs (hf.sub hs.1) (cl.rest_closed C)
    obtain ⟨P,sp,pp,ep⟩ := maximum (rest F C)
    exact ep.symm.le.trans ((pack_le (sp.trans hs.1) pp).trans hc)

theorem packing_three_graph (G : SimpleGraph V) (h : nu (graphFamily G) ≤ 3) :
    tau (graphFamily G) ≤ 2*nu (graphFamily G) := by
  classical
  exact packing_three (graph_tri G) (closed_faces G.edgeFinset) h

end TuzaTriangleTransversal
