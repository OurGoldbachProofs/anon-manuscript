import TuzaTriangleTransversal.TttSmall

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {V : Type} [DecidableEq V]
variable {P Q M F S : Family (Edge V)} {t u B : Finset (Edge V)} {e : Edge V}

def red (P : Family (Edge V)) (B : Finset (Edge V)) := supp P \ B

def blue (P : Family (Edge V)) (B : Finset (Edge V)) := supp P ∩ B

def Bicolor (F : Family (Edge V)) (B : Finset (Edge V)) : Prop :=
  Triangles F ∧ ∀ t ∈ F, (t ∩ B).card = 2

def Exclusive (F : Family (Edge V)) (e : Edge V) : Prop :=
  ∀ t ∈ F, ∀ u ∈ F, e ∈ t → e ∈ u → t = u

noncomputable def lone (P F : Family (Edge V)) (B : Finset (Edge V)) := by
  classical
  exact (red P B).filter (Exclusive F)

theorem mem_lone : e ∈ lone P F B ↔ e ∈ red P B ∧ Exclusive F e := by
  classical
  exact Finset.mem_filter

theorem lone_sub (P F : Family (Edge V)) (B : Finset (Edge V)) :
    lone P F B ⊆ red P B := fun _ he => (mem_lone.mp he).1

theorem Bicolor.sub (hf : Bicolor F B) (hs : P ⊆ F) : Bicolor P B :=
  ⟨hf.1.sub hs,fun t ht => hf.2 t (hs ht)⟩

theorem Bicolor.red_card (hf : Bicolor P B) (pp : Packs P) : (red P B).card = P.card := by
  have := Finset.card_sdiff_add_card_inter (supp P) B
  have := hf.1.total pp
  have := screen pp hf.2
  unfold red
  omega

theorem Bicolor.unique (hf : Bicolor F B) (ht : t ∈ F) {f : Edge V}
    (he : e ∈ t) (hf' : f ∈ t) (ne : e ∉ B) (nf : f ∉ B) : e = f := by
  have hc := Finset.card_sdiff_add_card_inter t B
  rw [hf.2 _ ht,(hf.1 _ ht).size] at hc
  exact Finset.card_le_one.mp (show (t \ B).card ≤ 1 by omega) e
    (Finset.mem_sdiff.mpr ⟨he,ne⟩) f (Finset.mem_sdiff.mpr ⟨hf',nf⟩)

theorem Bicolor.spokes (hf : Bicolor F B) (ht : t ∈ F) (he : e ∈ t) (ne : e ∉ B)
    {f : Edge V} (h : f ∈ t) (hn : f ≠ e) : f ∈ B := by
  by_contra k
  exact hn (hf.unique ht h he k ne)

theorem Bicolor.two_blue (hf : Bicolor F B) (ht : t ∈ F)
    {x y : Edge V} (hx : x ∈ t) (hy : y ∈ t) (bx : x ∈ B) (by' : y ∈ B)
    (hxy : x ≠ y) : t ∩ B = {x,y} := by
  have hs : ({x,y} : Finset _) ⊆ t ∩ B := Finset.insert_subset
    (Finset.mem_inter.mpr ⟨hx,bx⟩) (Finset.singleton_subset_iff.mpr
      (Finset.mem_inter.mpr ⟨hy,by'⟩))
  exact (Finset.eq_of_subset_of_card_le hs (by rw [hf.2 _ ht,Finset.card_pair hxy])).symm

theorem red_page (he : e ∈ red P B) : ∃ t ∈ P, e ∈ t := mem_supp.mp (Finset.mem_sdiff.mp he).1

theorem red_not (he : e ∈ red P B) : e ∉ B := (Finset.mem_sdiff.mp he).2

theorem red_residual (hf : Bicolor F B) (hp : Hits (supp P) F)
    (hs : S ⊆ rest F (blue P B)) : red S B ⊆ red P B := by
  intro e he
  obtain ⟨t,ht,et⟩ := red_page he
  obtain ⟨h₁,h₂⟩ := mem_rest.mp (hs ht)
  obtain ⟨f,hf₁,hf₂⟩ := Finset.not_disjoint_iff.mp (hp _ h₁)
  have hn : f ∉ B := fun h => Finset.disjoint_left.mp h₂ hf₁ (Finset.mem_inter.mpr ⟨hf₂,h⟩)
  rw [hf.unique h₁ et hf₁ (red_not he) hn]
  exact Finset.mem_sdiff.mpr ⟨hf₂,hn⟩

def ApartBlue (P : Family (Edge V)) (B : Finset (Edge V)) : Prop :=
  ∀ t ∈ P, ∀ u ∈ P, ∀ e ∈ t, e ∈ u → e ∈ B → t = u

theorem Packs.apart_blue (pp : Packs P) (B : Finset (Edge V)) : ApartBlue P B := by
  intro t ht u hu e he he' _
  by_contra hn
  exact Finset.disjoint_left.mp (show Disjoint t u from pp ht hu hn) he he'

theorem ApartBlue.extend (hp : ApartBlue P B) (hq : ApartBlue Q B)
    (h : ∀ t ∈ Q, Disjoint t (blue P B)) : ApartBlue (P ∪ Q) B := by
  intro t ht u hu e he he' hb
  rcases Finset.mem_union.mp ht with a|a <;> rcases Finset.mem_union.mp hu with b|b
  · exact hp t a u b e he he' hb
  · exact (Finset.disjoint_left.mp (h u b) he' (Finset.mem_inter.mpr ⟨part_supp a he,hb⟩)).elim
  · exact (Finset.disjoint_left.mp (h t a) he (Finset.mem_inter.mpr ⟨part_supp b he',hb⟩)).elim
  · exact hq t a u b e he he' hb

theorem anchor (hf : Bicolor M B) (hb : ApartBlue M B)
    (hit : ∀ Z ⊆ M, Packs Z → Z.card = (red P B).card → ¬ Disjoint t (supp Z)) :
    ∃ e ∈ red P B, ∀ r ∈ M, e ∈ r → ¬ Disjoint t r := by
  classical
  by_contra! h
  choose! f hs he hd using h
  let Z := (red P B).image f
  have sub : Z ⊆ M := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact hs _ hi
  have inj : Set.InjOn f ↑(red P B) := by
    intro i hi j hj h'
    exact hf.unique (hs i hi) (he i hi) (h'.symm ▸ he j hj) (red_not hi) (red_not hj)
  have pz : Packs Z := by
    intro x hx y hy hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.disjoint_left.mpr fun e hx hy => ?_
    by_cases h' : e ∈ B
    · exact hn (hb _ (hs _ hi) _ (hs _ hj) e hx hy h')
    have h₁ := hf.unique (hs _ hi) (he _ hi) hx (red_not hi) h'
    have h₂ := hf.unique (hs _ hj) (he _ hj) hy (red_not hj) h'
    exact hn (congrArg f (h₁.trans h₂.symm))
  apply hit Z sub pz (Finset.card_image_of_injOn inj)
  apply (Finset.disjoint_biUnion_right ..).mpr
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact hd i hi

def unusedBlue (P Q : Family (Edge V)) (B : Finset (Edge V)) :=
  blue (P.filter (fun r => Disjoint r (red Q B))) B

theorem unused_card (hp : Bicolor P B) (pp : Packs P)
    (hq : Bicolor Q B) (pq : Packs Q) (hs : red Q B ⊆ red P B) :
    (unusedBlue P Q B).card + 2 * Q.card ≤ 2 * P.card := by
  let L := P.filter (fun r => Disjoint r (red Q B))
  have sl : L ⊆ P := Finset.filter_subset ..
  have ss : red L B ⊆ red P B \ red Q B := by
    intro e he
    obtain ⟨r,hr,her⟩ := red_page he
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨part_supp (sl hr) her,red_not he⟩,
      fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp hr).2 her h⟩
  have hl := Finset.card_le_card ss
  rw [Finset.card_sdiff_of_subset hs,hp.red_card pp,hq.red_card pq,
    (hp.sub sl).red_card (pp.sub sl)] at hl
  have he : (unusedBlue P Q B).card = 2 * L.card := screen (pp.sub sl) (hp.sub sl).2
  have hg := Finset.card_le_card hs
  rw [hq.red_card pq,hp.red_card pp] at hg
  omega


theorem paired_ne (hp : Bicolor P B) (hr : t ∈ P) (hu : Disjoint u (blue P B)) :
    t ≠ u := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (t ∩ B).card by rw [hp.2 _ hr]; decide)
  obtain ⟨ht,hb⟩ := Finset.mem_inter.mp hx
  intro h
  exact Finset.disjoint_left.mp hu (h ▸ ht) (Finset.mem_inter.mpr ⟨part_supp hr ht,hb⟩)

theorem force_paired (hp : Bicolor P B)
    (ht : Disjoint t (unusedBlue P Q B)) (htr : Disjoint t (red P B))
    (he : e ∈ red P B) (hh : ∀ r ∈ P, e ∈ r → ¬ Disjoint t r) :
    e ∈ red Q B := by
  obtain ⟨r,hr,her⟩ := red_page he
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp (hh _ hr her)
  have hb : x ∈ B := hp.spokes hr her (red_not he) hx'
    (fun eq => Finset.disjoint_left.mp htr hx (eq ▸ he))
  by_contra hn
  have hd : Disjoint r (red Q B) := by
    refine Finset.disjoint_left.mpr fun f hf hf' => ?_
    exact hn ((hp.unique hr her hf (red_not he) (red_not hf')).symm ▸ hf')
  exact Finset.disjoint_left.mp ht hx (Finset.mem_inter.mpr
    ⟨part_supp (Finset.mem_filter.mpr ⟨hr,hd⟩) hx',hb⟩)

theorem lone_clear (hf : Bicolor F B) (sp : P ⊆ F) (sq : Q ⊆ F)
    (hq : ∀ u ∈ Q, Disjoint u (blue P B)) (ht : t ∈ F)
    (hu : Disjoint t (unusedBlue P Q B))
    (hd : Disjoint t (red P B \ lone P F B)) : Disjoint t (red P B) := by
  refine Finset.disjoint_left.mpr fun e he he' => ?_
  have hl : e ∈ lone P F B := by
    by_contra h
    exact Finset.disjoint_left.mp hd he (Finset.mem_sdiff.mpr ⟨he',h⟩)
  obtain ⟨r,hr,her⟩ := red_page he'
  have exc := (mem_lone.mp hl).2
  have eq := exc _ ht _ (sp hr) he her
  subst r
  have h : Disjoint t (red Q B) := by
    refine Finset.disjoint_left.mpr fun f h₁ h₂ => ?_
    obtain ⟨u,hu,fu⟩ := red_page h₂
    have fe := hf.unique ht h₁ he (red_not h₂) (red_not he')
    exact paired_ne (hf.sub sp) hr (hq _ hu) (exc _ ht _ (sq hu) he (fe ▸ fu))
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (t ∩ B).card by rw [hf.2 _ ht]; decide)
  obtain ⟨hxt,hxb⟩ := Finset.mem_inter.mp hx
  exact Finset.disjoint_left.mp hu hxt (Finset.mem_inter.mpr
    ⟨part_supp (Finset.mem_filter.mpr ⟨hr,h⟩) hxt,hxb⟩)

theorem private_cut (hf : Bicolor F B) (sp : P ⊆ F) (pp : Packs P)
    (hit : Hits (supp P) F) : tau F + (lone P F B).card ≤ 3 * P.card := by
  let R := red P B \ lone P F B
  have h : Hits (blue P B ∪ R) F := by
    intro t ht hd
    obtain ⟨hb,hr⟩ := Finset.disjoint_union_right.mp hd
    have he : unusedBlue P ∅ B = blue P B := by simp [unusedBlue,red,supp]
    have hc := lone_clear hf sp (Finset.empty_subset _) (by simp) ht (he.symm ▸ hb) hr
    obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp (hit t ht)
    by_cases k : x ∈ B
    · exact Finset.disjoint_left.mp hb hx (Finset.mem_inter.mpr ⟨hx',k⟩)
    · exact Finset.disjoint_left.mp hc hx (Finset.mem_sdiff.mpr ⟨hx',k⟩)
  have hsum := (cover_le h).trans (Finset.card_union_le ..)
  have he : R.card + (lone P F B).card = P.card := by
    rw [← (hf.sub sp).red_card pp]
    exact Finset.card_sdiff_add_card_eq_card (lone_sub ..)
  have hblue : (blue P B).card = 2 * P.card := screen pp (hf.sub sp).2
  omega

end TuzaTriangleTransversal
