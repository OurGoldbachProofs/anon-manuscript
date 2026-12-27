import TuzaTriangleTransversal.TttSheets

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {V : Type} [DecidableEq V]
variable {P Q F S : Family (Edge V)} {t u r B : Finset (Edge V)} {e : Edge V}

abbrev Quad (V : Type) := V × V × V × V

def Corners (v : Quad V) (e : Edge V) (r u : Finset (Edge V)) : Prop :=
  let (a,b,x,y) := v
  a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y ∧
  e = s(a,b) ∧ r = face a b x ∧ u = face a b y

def Turn (v : Quad V) (t : Finset (Edge V)) : Prop :=
  let (a,b,x,y) := v
  t = face a x y ∨ t = face b x y

def opposite (v : Quad V) : Edge V := s(v.2.2.1,v.2.2.2)

theorem corners_exist (hr : Triangle r) (hu : Triangle u) (hn : r ≠ u)
    (er : e ∈ r) (eu : e ∈ u) : ∃ v, Corners v e r u := by
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨x,hab,hax,hbx,rfl⟩ := orient hr er
    obtain ⟨y,_,hay,hby,rfl⟩ := orient hu eu
    exact ⟨(a,b,x,y),hab,hax,hay,hbx,hby,fun h => hn (by rw [h]),rfl,rfl,rfl⟩

variable {v : Quad V}

theorem Corners.turn (hv : Corners v e r u) (ht : Triangle t)
    (h : ¬ Disjoint t r) (h' : ¬ Disjoint t u) (he : e ∉ t) : Turn v t := by
  rcases v with ⟨a,b,x,y⟩
  obtain ⟨hab,hax,hay,hbx,hby,hxy,rfl,rfl,rfl⟩ := hv
  obtain ⟨i,hi,hi'⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨j,hj,hj'⟩ := Finset.not_disjoint_iff.mp h'
  rcases mem_face.mp hi' with rfl|rfl|rfl
  · exact (he hi).elim
  · rcases mem_face.mp hj' with rfl|rfl|rfl
    · exact (he hj).elim
    · exact Or.inl (corner ht hi hj hxy)
    · exact (crossing ht hi hj hab hay hbx hxy).elim
  · rcases mem_face.mp hj' with rfl|rfl|rfl
    · exact (he hj).elim
    · exact (crossing ht hi hj hab.symm hby hax hxy).elim
    · exact Or.inr (corner ht hi hj hxy)

theorem Turn.hits (h : Turn v t) : opposite v ∈ t := by
  rcases v with ⟨a,b,x,y⟩
  change t = face a x y ∨ t = face b x y at h
  rcases h with rfl|rfl <;> simp [opposite,face]

theorem Corners.third (hv : Corners v e r u) (hh : Turn v t)
    {w : Finset (Edge V)} (hw : Triangle w) (ew : e ∈ w)
    (hr : w ≠ r) (hu : w ≠ u) : Disjoint t w := by
  rcases v with ⟨a,b,x,y⟩
  obtain ⟨hab,hax,hay,hbx,hby,hxy,rfl,rfl,rfl⟩ := hv
  obtain ⟨z,_,haz,hbz,rfl⟩ := orient hw ew
  have hz : z ≠ x := fun h => hr (by rw [h])
  have hz' : z ≠ y := fun h => hu (by rw [h])
  change t = face a x y ∨ t = face b x y at hh
  rcases hh with rfl|rfl <;> rw [Finset.disjoint_left] <;> intro i hi hi' <;>
    rcases mem_face.mp hi with rfl|rfl|rfl <;> simp only [mem_face,Sym2.eq_iff] at hi' <;> grind

theorem private_spine (hf : Bicolor F B) (sp : P ⊆ F) (pp : Packs P)
    (ep : P.card = nu F) (ss : S ⊆ rest F (blue P B))
    (hr : r ∈ P) (hu : u ∈ S) (he : e ∈ red P B) (er : e ∈ r) (eu : e ∈ u)
    (ht : t ∈ F) (hd : Disjoint t (red P B))
    (h : ¬ Disjoint t r) (h' : ¬ Disjoint t u) : Exclusive S e := by
  have hs : S ⊆ F := ss.trans (rest_sub ..)
  have du := (mem_rest.mp (ss hu)).2
  have ne := paired_ne (hf.sub sp) hr du
  have et : e ∉ t := fun k => Finset.disjoint_left.mp hd k he
  obtain ⟨v,hv⟩ := corners_exist (hf.1 _ (sp hr)) (hf.1 _ (hs hu)) ne er eu
  obtain ⟨i,hi,hi'⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨j,hj,hj'⟩ := Finset.not_disjoint_iff.mp h'
  have bi := hf.spokes (sp hr) er (red_not he) hi' (fun k => et (k ▸ hi))
  have bj := hf.spokes (hs hu) eu (red_not he) hj' (fun k => et (k ▸ hj))
  have jp : j ∉ supp P := fun k => Finset.disjoint_left.mp du hj' (Finset.mem_inter.mpr ⟨k,bj⟩)
  have eq := hf.two_blue ht hi hj bi bj (fun k => jp (k ▸ part_supp hr hi'))
  have dt : Disjoint t (supp (P.erase r)) := by
    refine Finset.disjoint_left.mpr fun f ft fp => ?_
    have fP := supp_mono (Finset.erase_subset ..) fp
    have fb : f ∈ B := by
      by_contra k
      exact Finset.disjoint_left.mp hd ft (Finset.mem_sdiff.mpr ⟨fP,k⟩)
    have hm := Finset.mem_inter.mpr ⟨ft,fb⟩
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact Finset.disjoint_left.mp (pp.away hr) hi' fp
    · exact jp fP
  have one : ∀ w ∈ S, e ∈ w → w = u := by
    intro w hw ew
    by_contra hn
    have dw := (mem_rest.mp (ss hw)).2
    have dwr : Disjoint w (supp (P.erase r)) := by
      refine Finset.disjoint_left.mpr fun f fw fp => ?_
      have fP := supp_mono (Finset.erase_subset ..) fp
      have fn : f ∉ B := fun k => Finset.disjoint_left.mp dw fw (Finset.mem_inter.mpr ⟨fP,k⟩)
      have fe := hf.unique (hs hw) fw ew fn (red_not he)
      exact Finset.disjoint_left.mp (pp.away hr) er (fe ▸ fp)
    exact cannot_double hf.1.proper sp pp ep hr ht (hs hw) dt dwr
      (hv.third (hv.turn (hf.1 _ ht) h h' et) (hf.1 _ (hs hw)) ew
        (paired_ne (hf.sub sp) hr dw).symm hn)
  exact fun _ ha _ hb ea eb => (one _ ha ea).trans (one _ hb eb).symm


def Valid (v : Quad V) : Prop :=
  let (a,b,x,y) := v
  a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y

theorem valid_corners (hv : Corners v e r u) : Valid v := by
  rcases v with ⟨a,b,x,y⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := hv
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

def BlueSides (v : Quad V) (B : Finset (Edge V)) : Prop :=
  let (a,b,x,y) := v
  s(a,x) ∈ B ∧ s(a,y) ∈ B ∧ s(b,x) ∈ B ∧ s(b,y) ∈ B

theorem sides_blue (hv : Corners v e r u) (hf : Bicolor F B)
    (hr : r ∈ F) (hu : u ∈ F) (ne : e ∉ B) : BlueSides v B := by
  rcases v with ⟨a,b,x,y⟩
  obtain ⟨hab,hax,hay,hbx,hby,hxy,rfl,rfl,rfl⟩ := hv
  exact ⟨hf.spokes hr (by simp [face]) ne (by simp [face]) (by simp; grind),
    hf.spokes hu (by simp [face]) ne (by simp [face]) (by simp; grind),
    hf.spokes hr (by simp [face]) ne (by simp [face]) (by simp; grind),
    hf.spokes hu (by simp [face]) ne (by simp [face]) (by simp; grind)⟩

theorem book_turns (hf : Bicolor F B) (sp : P ⊆ F) (pp : Packs P) (ep : P.card = nu F)
    (ss : S ⊆ rest F (blue P B)) (sq : Q ⊆ S) (pq : Packs Q) :
    ∃ T : Finset (Quad V), T.card ≤ (lone Q S B).card ∧ (∀ v ∈ T, Valid v ∧ BlueSides v B) ∧
      ∀ t ∈ F, Disjoint t (unusedBlue P Q B) → Disjoint t (red P B) →
        ∃ v ∈ T, Turn v t := by
  classical
  have hp := hf.sub sp
  have hs : S ⊆ F := ss.trans (rest_sub ..)
  have dq : ∀ u ∈ Q, Disjoint u (blue P B) := fun _ hu => (mem_rest.mp (ss (sq hu))).2
  have sub : red Q B ⊆ red P B :=
    red_residual hf (maximum_hits hf.1.proper sp pp ep) (sq.trans ss)
  let L := lone Q S B
  have hex : ∀ i : ↥L, ∃ v, ∃ r ∈ P, ∃ u ∈ Q,
      i.val ∈ r ∧ i.val ∈ u ∧ Corners v i.val r u := by
    intro i
    have ie := (mem_lone.mp i.property).1
    obtain ⟨r,hr,er⟩ := red_page (sub ie)
    obtain ⟨u,hu,eu⟩ := red_page ie
    obtain ⟨v,hv⟩ := corners_exist (hp.1 _ hr) (hf.1 _ (hs (sq hu)))
      (paired_ne hp hr (dq _ hu)) er eu
    exact ⟨v,r,hr,u,hu,er,eu,hv⟩
  choose f h using hex
  refine ⟨L.attach.image f,Finset.card_image_le.trans (by simp [L]),?_,?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨_,hr,_,hu,_,_,hi⟩ := h i
    exact ⟨valid_corners hi,sides_blue hi hf (sp hr) (hs (sq hu))
      (red_not (mem_lone.mp i.property).1)⟩
  intro t ht hw hd
  have hb := (pp.apart_blue B).extend (pq.apart_blue B) dq
  have sm := Finset.union_subset sp (sq.trans hs)
  obtain ⟨e,he,ha⟩ := anchor (P := P) (t := t) (hf.sub sm) hb (by
    intro Z sz pz ez
    rw [hp.red_card pp,ep] at ez
    exact maximum_hits hf.1.proper (sz.trans sm) pz ez t ht)
  have eq := force_paired hp hw hd he
    (fun _ hr er => ha _ (Finset.mem_union_left _ hr) er)
  obtain ⟨r,hr,er⟩ := red_page he
  obtain ⟨u,hu,eu⟩ := red_page eq
  have hl : e ∈ L := mem_lone.mpr ⟨eq,private_spine hf sp pp ep ss hr (sq hu) he
    er eu ht hd (ha _ (Finset.mem_union_left _ hr) er) (ha _ (Finset.mem_union_right _ hu) eu)⟩
  let i : ↥L := ⟨e,hl⟩
  obtain ⟨r',hr',u',hu',er',eu',hv⟩ := h i
  refine ⟨f i,Finset.mem_image_of_mem _ (Finset.mem_attach _ _),hv.turn (hf.1 _ ht)
    (ha _ (Finset.mem_union_left _ hr') er') (ha _ (Finset.mem_union_right _ hu') eu') ?_⟩
  exact fun k => Finset.disjoint_left.mp hd k he

theorem colored_first (hf : Bicolor F B) (sp : P ⊆ F) (pp : Packs P) (ep : P.card = nu F)
    (sq : Q ⊆ rest F (blue P B)) (pq : Packs Q) :
    tau F + 2*Q.card + (lone P F B).card ≤
      3*P.card + (lone Q (rest F (blue P B)) B).card := by
  let S := rest F (blue P B)
  let W := unusedBlue P Q B
  let R := red P B \ lone P F B
  obtain ⟨T,hT,_,ht⟩ := book_turns hf sp pp ep (Finset.Subset.refl S) sq pq
  have hh : Hits (W ∪ R ∪ T.image opposite) F := by
    intro t ht' hd
    rw [Finset.disjoint_union_right,Finset.disjoint_union_right] at hd
    have hc := lone_clear hf sp (sq.trans (rest_sub ..))
      (fun _ hu => (mem_rest.mp (sq hu)).2) ht' hd.1.1 hd.1.2
    obtain ⟨v,hv,hj⟩ := ht _ ht' hd.1.1 hc
    exact Finset.disjoint_left.mp hd.2 hj.hits (Finset.mem_image_of_mem _ hv)
  have hc : W.card + 2*Q.card ≤ 2*P.card := unused_card (hf.sub sp) pp
    (hf.sub (sq.trans (rest_sub ..))) pq (red_residual hf (maximum_hits hf.1.proper sp pp ep) sq)
  have hr : R.card + (lone P F B).card = P.card := by
    rw [← (hf.sub sp).red_card pp]
    exact Finset.card_sdiff_add_card_eq_card (lone_sub ..)
  have := (cover_le hh).trans (Finset.card_union_le ..)
  have := Finset.card_union_le W R
  have := Finset.card_image_le (s := T) (f := opposite)
  dsimp only [S] at hT
  omega

theorem colored_eight (hf : Bicolor F B) (sp : P ⊆ F) (pp : Packs P) (ep : P.card = nu F) :
    3*tau F + 2*(lone P F B).card ≤ 8*P.card := by
  let S := rest F (blue P B)
  obtain ⟨Q,sq,pq,eq⟩ := maximum S
  have he := colored_first hf sp pp ep sq pq
  have hs := hf.sub (rest_sub F (blue P B))
  have hu := private_cut hs sq pq (maximum_hits hs.1.proper sq pq eq)
  have hl := Finset.card_le_card (lone_sub Q S B)
  rw [(hs.sub sq).red_card pq] at hl
  have hb : (blue P B).card = 2*P.card := screen pp (hf.sub sp).2
  have := cut_le hf.1.proper (blue P B)
  dsimp only [S] at hl
  omega

theorem colored_quarters (hf : Bicolor F B) (sp : P ⊆ F) (pp : Packs P)
    (ep : P.card = nu F) :
    4*tau F + (lone P F B).card ≤ 9*P.card + 6*nu (rest F (blue P B)) := by
  obtain ⟨Q,sq,pq,eq⟩ := maximum (rest F (blue P B))
  have he := colored_first hf sp pp ep sq pq
  have h₁ := colored_eight (hf.sub (rest_sub ..)) sq pq eq
  have hb : (blue P B).card = 2*P.card := screen pp (hf.sub sp).2
  have := cut_le hf.1.proper (blue P B)
  omega

end TuzaTriangleTransversal
