import TuzaTriangleTransversal.TttGeneral
import TuzaTriangleTransversal.TttIntersections

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {V : Type} [DecidableEq V] {F : Family (Edge V)} {t u j : Finset (Edge V)}

theorem meet_one (ht : Triangle t) (hu : Triangle u) (hne : t ≠ u)
    (h : ¬ Disjoint t u) : (t ∩ u).card = 1 := by
  obtain ⟨e,he,he'⟩ := Finset.not_disjoint_iff.mp h
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨x,hab,hax,hbx,rfl⟩ := orient ht he
    obtain ⟨y,_,hay,hby,rfl⟩ := orient hu he'
    have hxy : x ≠ y := fun e => hne (by rw [e])
    apply Finset.card_eq_one.mpr
    refine ⟨s(a,b),Finset.ext fun z => ?_⟩
    simp only [Finset.mem_inter,mem_face,Finset.mem_singleton]
    have h₁ : s(a,x) ≠ s(a,y) := by simp; grind
    have h₂ : s(a,x) ≠ s(b,y) := by simp; grind
    have h₃ : s(b,x) ≠ s(a,y) := by simp; grind
    have h₄ : s(b,x) ≠ s(b,y) := by simp; grind
    grind

theorem bridge_vertex (hj : Triangle j) (ht : ¬ Disjoint j t)
    (hu : ¬ Disjoint j u) :
    ∃ a b d, s(a,b) ∈ t ∧ s(a,d) ∈ u := by
  obtain ⟨e,he,he'⟩ := Finset.not_disjoint_iff.mp ht
  obtain ⟨f,hf,hf'⟩ := Finset.not_disjoint_iff.mp hu
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ d e =>
      by_cases h₁ : a = d
      · subst d; exact ⟨a,b,e,he',hf'⟩
      by_cases h₂ : a = e
      · subst e; exact ⟨a,b,d,he',by rwa [Sym2.eq_swap]⟩
      by_cases h₃ : d = b
      · subst d; exact ⟨b,a,e,by rwa [Sym2.eq_swap],hf'⟩
      by_cases h₄ : b = e
      · subst e; exact ⟨b,a,d,by rwa [Sym2.eq_swap],by rwa [Sym2.eq_swap]⟩
      exact (crossing hj he hf h₁ h₂ h₃ h₄).elim

variable [Fintype V]

theorem forced_bridge (hf : Triangles F) (hn : nu F = 2) (hk : 4 < tau F)
    (ht : t ∈ F) (hu : u ∈ F) (hd : Disjoint t u) {e f : Edge V}
    (he : e ∈ t) (hh : f ∈ u) :
    ∃ j ∈ F, ¬ Disjoint j t ∧ ¬ Disjoint j u ∧ e ∉ j ∧ f ∉ j := by
  let P : Family (Edge V) := {t,u}
  have ne : t ≠ u := fun h => Finset.disjoint_left.mp hd he (h ▸ he)
  have sp : P ⊆ F := by simp [P,Finset.insert_subset_iff,ht,hu]
  have pp : Packs P := by
    apply Packs.add (by simp [Packs])
    simpa [supp] using hd
  have ep : P.card = nu F := (Finset.card_pair ne).trans hn.symm
  let Y := F.filter (fun j => (j ∩ supp P).card = 1)
  obtain ⟨A,sa,pa,ea⟩ := maximum Y
  have sy : Y ⊆ F := Finset.filter_subset ..
  have hr := first_row hf sp pp ep (sa.trans sy) pa
    (fun _ hj => (Finset.mem_filter.mp (sa hj)).2)
  have hy := general (hf.sub sy)
  obtain ⟨C,hc,ec⟩ := minimum (hf.sub sy).proper
  have hc' : C.card ≤ 2 := by omega
  have hit : ¬ Hits (insert e (insert f C)) F := by
    intro h
    have := cover_le h
    have := Finset.card_insert_le e (insert f C)
    have := Finset.card_insert_le f C
    omega
  unfold Hits at hit
  push Not at hit
  obtain ⟨j,hj,hdj⟩ := hit
  have he' : e ∉ j := fun h => Finset.disjoint_left.mp hdj h (by simp)
  have hf' : f ∉ j := fun h => Finset.disjoint_left.mp hdj h (by simp)
  have hno : (j ∩ (t ∪ u)).card ≠ 1 := by
    intro h
    exact hc j (Finset.mem_filter.mpr ⟨hj,by simpa [P,supp] using h⟩)
      (hdj.mono_right ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
  have hz := maximum_hits hf.proper sp pp ep j hj
  simp only [P,supp_insert,show supp ({u} : Family (Edge V)) = u by simp [supp],
    Finset.disjoint_union_right] at hz
  rw [Finset.inter_union_distrib_left] at hno
  refine ⟨j,hj,?_,?_,he',hf'⟩
  · intro h
    rw [Finset.disjoint_iff_inter_eq_empty.mp h,Finset.empty_union] at hno
    exact hno (meet_one (hf j hj) (hf u hu) (fun k => hf' (k.symm ▸ hh))
      (fun h' => hz ⟨h,h'⟩))
  · intro h
    rw [Finset.disjoint_iff_inter_eq_empty.mp h,Finset.union_empty] at hno
    exact hno (meet_one (hf j hj) (hf t ht) (fun k => he' (k.symm ▸ he))
      (fun h' => hz ⟨h',h⟩))


theorem common_point (hf : Triangles F) (hn : nu F = 2) (hk : 4 < tau F)
    (ht : t ∈ F) (hu : u ∈ F) (hd : Disjoint t u) :
    ∃ a b d, s(a,b) ∈ t ∧ s(a,d) ∈ u := by
  obtain ⟨_,he⟩ := hf.proper t ht
  obtain ⟨_,hh⟩ := hf.proper u hu
  obtain ⟨j,hj,h₁,h₂,_⟩ := forced_bridge hf hn hk ht hu hd he hh
  exact bridge_vertex (hf j hj) h₁ h₂

omit [Fintype V] in
theorem spoke_distinct {a b c d e : V}
    (hd : Disjoint (face a b c) (face a d e)) :
    b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e := by
  have h := Finset.disjoint_left.mp hd
  exact ⟨fun k => h (show s(a,b) ∈ face a b c by simp [face]) (by simp [face,k]),
    fun k => h (show s(a,b) ∈ face a b c by simp [face]) (by simp [face,k]),
    fun k => h (show s(a,c) ∈ face a b c by simp [face]) (by simp [face,k]),
    fun k => h (show s(a,c) ∈ face a b c by simp [face]) (by simp [face,k])⟩

theorem forced_spokes (hf : Triangles F) (hn : nu F = 2) (hk : 4 < tau F)
    {a b c d e : V} (ht : face a b c ∈ F) (hu : face a d e ∈ F)
    (hd : Disjoint (face a b c) (face a d e)) :
    face a c e ∈ F := by
  obtain ⟨j,hj,h₁,h₂,h₃,h₄⟩ := forced_bridge hf hn hk ht hu hd
    (show s(a,b) ∈ face a b c by simp [face]) (show s(a,d) ∈ face a d e by simp [face])
  obtain ⟨f,hf₁,hf₂⟩ := Finset.not_disjoint_iff.mp h₁
  obtain ⟨g,hg₁,hg₂⟩ := Finset.not_disjoint_iff.mp h₂
  obtain ⟨hbd,hbe,hcd,hce⟩ := spoke_distinct hd
  have ha : a ≠ c := by
    obtain ⟨_,k,_⟩ := orient (hf _ ht) (show s(a,c) ∈ face a b c by simp [face])
    exact k
  have hb : a ≠ b := by
    obtain ⟨_,k,_⟩ := orient (hf _ ht) (show s(a,b) ∈ face a b c by simp [face])
    exact k
  have he : a ≠ e := by
    obtain ⟨_,k,_⟩ := orient (hf _ hu) (show s(a,e) ∈ face a d e by simp [face])
    exact k
  have ht' : a ≠ d := by
    obtain ⟨_,k,_⟩ := orient (hf _ hu) (show s(a,d) ∈ face a d e by simp [face])
    exact k
  rcases mem_face.mp hf₂ with rfl|rfl|rfl
  · exact (h₃ hf₁).elim
  · rcases mem_face.mp hg₂ with rfl|rfl|rfl
    · exact (h₄ hg₁).elim
    · rwa [corner (hf _ hj) hf₁ hg₁ hce] at hj
    · exact (crossing (hf _ hj) hf₁ hg₁ ht' he hcd.symm hce).elim
  · rcases mem_face.mp hg₂ with rfl|rfl|rfl
    · exact (h₄ hg₁).elim
    · exact (crossing (hf _ hj) hf₁ hg₁ hb.symm hbe ha hce).elim
    · exact (crossing (hf _ hj) hf₁ hg₁ hbd hbe hcd.symm hce).elim


variable {E : Finset (Edge V)}

theorem inside_clique (hn : nu (faces E) = 2) (hk : 4 < tau (faces E))
    {S : Finset V} (hs : S.card = 5)
    (cl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → s(x,y) ∈ E)
    {x y z : V} (ht : face x y z ∈ faces E) : x ∈ S := by
  by_contra h
  have hl := Finset.le_card_sdiff {y,z} S
  have hc : ({y,z} : Finset V).card ≤ 2 := Finset.card_le_two
  obtain ⟨a,ha,b,hb,c,hc',hab,hac,hbc⟩ := Finset.two_lt_card.mp
    (show 2 < (S \ {y,z}).card by omega)
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,not_or] at ha hb hc'
  have hu : face a b c ∈ faces E := mem_faces.mpr ⟨by
    simp [face,Finset.insert_subset_iff,cl a ha.1 b hb.1 hab,cl a ha.1 c hc'.1 hac,
      cl b hb.1 c hc'.1 hbc],a,b,c,hab,hac,hbc,rfl⟩
  have hd : Disjoint (face x y z) (face a b c) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    rcases mem_face.mp hi with rfl|rfl|rfl <;>
      simp only [mem_face,Sym2.eq_iff] at hi' <;> grind
  obtain ⟨v,w,d,hv,hw⟩ := common_point (faces_tri E) hn hk ht hu hd
  simp only [mem_face,Sym2.eq_iff] at hv hw
  grind

omit [Fintype V] in
theorem face_flip (a b c : V) : face a c b = face a b c := by
  ext
  simp only [mem_face,show s(c,b) = s(b,c) from Sym2.eq_swap]
  tauto

omit [Fintype V] in
theorem split_hit {a b c d e x y : V} (hxy : x ≠ y)
    (hx : x ∈ ({a,b,c,d,e} : Finset V)) (hy : y ∈ ({a,b,c,d,e} : Finset V))
    (hm : s(x,y) ∉ ({s(a,b),s(c,d),s(c,e),s(d,e)} : Finset (Edge V))) :
    x ∈ ({a,b} : Finset V) ↔ y ∉ ({a,b} : Finset V) := by
  simp only [Finset.mem_insert,Finset.mem_singleton,Sym2.eq_iff] at *
  grind

theorem small_faces (E : Finset (Edge V)) (hn : nu (faces E) ≤ 2) :
    tau (faces E) ≤ 2 * nu (faces E) := by
  have hf := faces_tri E
  by_contra! hk
  have hg := general hf
  have h₂ : nu (faces E) = 2 := by omega
  have h₄ : 4 < tau (faces E) := by omega
  obtain ⟨P,sp,pp,ep⟩ := maximum (faces E)
  obtain ⟨t,u,hne,rfl⟩ := Finset.card_eq_two.mp (ep.trans h₂)
  have ht := sp (show t ∈ ({t,u} : Family (Edge V)) by simp)
  have hu := sp (show u ∈ ({t,u} : Family (Edge V)) by simp)
  have hd : Disjoint t u := pp (by simp) (by simp) hne
  obtain ⟨a,b,d,ha,hb⟩ := common_point hf h₂ h₄ ht hu hd
  obtain ⟨c,hab,hac,hbc,rfl⟩ := orient (hf t ht) ha
  obtain ⟨e,had,hae,hde,rfl⟩ := orient (hf u hu) hb
  obtain ⟨hbd,hbe,hcd,hce⟩ := spoke_distinct hd
  have ac := forced_spokes hf h₂ h₄ ht hu hd
  have ht' : face a c b ∈ faces E := by rwa [face_flip]
  have hu' : face a e d ∈ faces E := by rwa [face_flip]
  have ad := forced_spokes hf h₂ h₄ ht hu' (by rwa [face_flip a d e])
  have ae := forced_spokes hf h₂ h₄ ht' hu (by rwa [face_flip a b c])
  have af := forced_spokes hf h₂ h₄ ht' hu' (by rwa [face_flip a b c,face_flip a d e])
  let S : Finset V := {a,b,c,d,e}
  have hs : S.card = 5 := by simp [S,hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde]
  have cl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → s(x,y) ∈ E := by
    have v₁ := (mem_faces.mp ht).1
    have v₂ := (mem_faces.mp hu).1
    have v₃ := (mem_faces.mp ac).1
    have v₄ := (mem_faces.mp ad).1
    have v₅ := (mem_faces.mp ae).1
    have v₆ := (mem_faces.mp af).1
    simp only [face,Finset.insert_subset_iff,Finset.singleton_subset_iff] at v₁ v₂ v₃ v₄ v₅ v₆
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    obtain ⟨_,_,_⟩ := v₁
    obtain ⟨_,_,_⟩ := v₂
    obtain ⟨_,_,_⟩ := v₃
    obtain ⟨_,_,_⟩ := v₄
    obtain ⟨_,_,_⟩ := v₅
    obtain ⟨_,_,_⟩ := v₆
    rintro x (rfl|rfl|rfl|rfl|rfl) y (rfl|rfl|rfl|rfl|rfl) hn' <;>
      first | exact (hn' rfl).elim | assumption | rwa [Sym2.eq_swap]
  let C : Finset (Edge V) := {s(a,b),s(c,d),s(c,e),s(d,e)}
  have hit : Hits C (faces E) := by
    intro j hj h
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := hf j hj
    have hx := inside_clique h₂ h₄ hs cl hj
    have hy := inside_clique h₂ h₄ hs cl (show face y z x ∈ faces E by rwa [face_rotate])
    have hz := inside_clique h₂ h₄ hs cl (show face z x y ∈ faces E by
      rwa [face_rotate y z x,face_rotate])
    have h₁ := split_hit hxy hx hy (Finset.disjoint_left.mp h (by simp [face]))
    have h₂' := split_hit hxz hx hz (Finset.disjoint_left.mp h (by simp [face]))
    have h₃ := split_hit hyz hy hz (Finset.disjoint_left.mp h (by simp [face]))
    tauto
  exact (not_lt_of_ge ((cover_le hit).trans Finset.card_le_four)) h₄

theorem small_packing (G : SimpleGraph V) (h : nu (graphFamily G) ≤ 2) :
    tau (graphFamily G) ≤ 2 * nu (graphFamily G) := by
  classical
  exact small_faces G.edgeFinset h

end TuzaTriangleTransversal
