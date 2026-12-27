import TuzaTriangleTransversal.TttCorners

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {V : Type} [DecidableEq V]
variable {P Q A W F S : Family (Edge V)} {B : Finset (Edge V)}

theorem triple_pages (hf : Bicolor F B) (hw : Triangles W) (sp : P ⊆ F)
    (pp : Packs P) (ep : P.card = nu F)
    (maxi : ∀ Z ⊆ P ∪ Q ∪ A, Packs Z → Z.card = nu F → Hits (supp Z) W)
    (ss : S ⊆ rest F (blue P B)) (sq : Q ⊆ S) (pq : Packs Q) (eq : Q.card = nu S)
    (sa : A ⊆ rest S (blue Q B)) (pa : Packs A) :
    tau W + Q.card + A.card ≤ 3*P.card := by
  classical
  have hp := hf.sub sp
  have hs : S ⊆ F := ss.trans (rest_sub ..)
  have hS := hf.sub hs
  have hq := hS.sub sq
  have ha := hS.sub (sa.trans (rest_sub ..))
  have dq : ∀ u ∈ Q, Disjoint u (blue P B) := fun _ hu => (mem_rest.mp (ss (sq hu))).2
  have da : ∀ u ∈ A, Disjoint u (blue Q B) := fun _ hu => (mem_rest.mp (sa hu)).2
  have dp : ∀ u ∈ A, Disjoint u (blue P B) := fun _ hu =>
    (mem_rest.mp (ss (mem_rest.mp (sa hu)).1)).2
  have sub : red Q B ⊆ red P B :=
    red_residual hf (maximum_hits hf.1.proper sp pp ep) (sq.trans ss)
  have sub' : red A B ⊆ red Q B :=
    red_residual hS (maximum_hits hS.1.proper sq pq eq) sa
  let L := red Q B \ red A B
  have hex : ∀ i : ↥L, ∃ v, ∃ r ∈ P, ∃ u ∈ Q,
      i.val ∈ r ∧ i.val ∈ u ∧ Corners v i.val r u := by
    intro i
    have ie := (Finset.mem_sdiff.mp i.property).1
    obtain ⟨r,hr,er⟩ := red_page (sub ie)
    obtain ⟨u,hu,eu⟩ := red_page ie
    obtain ⟨v,hv⟩ := corners_exist (hp.1 _ hr) (hq.1 _ hu)
      (paired_ne hp hr (dq _ hu)) er eu
    exact ⟨v,r,hr,u,hu,er,eu,hv⟩
  choose f h using hex
  let C := unusedBlue P Q B
  let D := L.attach.image (fun i => opposite (f i))
  have hit : Hits (C ∪ red P B ∪ D) W := by
    intro t ht hd
    rw [Finset.disjoint_union_right,Finset.disjoint_union_right] at hd
    have hb := ((pp.apart_blue B).extend (pq.apart_blue B) dq).extend (pa.apart_blue B) (by
      intro u hu
      unfold blue
      rw [supp_union,Finset.union_inter_distrib_right,Finset.disjoint_union_right]
      exact ⟨dp _ hu,da _ hu⟩)
    have sm := Finset.union_subset (Finset.union_subset sp (sq.trans hs))
      ((sa.trans (rest_sub ..)).trans hs)
    obtain ⟨e,he,han⟩ := anchor (P := P) (t := t) (hf.sub sm) hb (by
      intro Z sz pz ez
      rw [hp.red_card pp,ep] at ez
      exact maxi Z sz pz ez t ht)
    have hr : ∀ r ∈ P, e ∈ r → ¬ Disjoint t r := fun _ h' =>
      han _ (Finset.mem_union_left _ (Finset.mem_union_left _ h'))
    have hu : ∀ u ∈ Q, e ∈ u → ¬ Disjoint t u := fun _ h' =>
      han _ (Finset.mem_union_left _ (Finset.mem_union_right _ h'))
    have et : e ∉ t := fun k => Finset.disjoint_left.mp hd.1.2 k he
    have eq' := force_paired hp hd.1.1 hd.1.2 he hr
    have hn : e ∉ red A B := by
      intro k
      obtain ⟨r,hr',er⟩ := red_page he
      obtain ⟨u,hu',eu⟩ := red_page eq'
      obtain ⟨w,hw',ew⟩ := red_page k
      obtain ⟨v,hv⟩ := corners_exist (hp.1 _ hr') (hq.1 _ hu')
        (paired_ne hp hr' (dq _ hu')) er eu
      have hh := hv.turn (hw _ ht) (hr _ hr' er) (hu _ hu' eu) et
      exact han _ (Finset.mem_union_right _ hw') ew
        (hv.third hh (ha.1 _ hw') ew (paired_ne hp hr' (dp _ hw')).symm
          (paired_ne hq hu' (da _ hw')).symm)
    let i : ↥L := ⟨e,Finset.mem_sdiff.mpr ⟨eq',hn⟩⟩
    obtain ⟨r,hr',u,hu',er,eu,hv⟩ := h i
    have hh := hv.turn (hw _ ht) (hr _ hr' er) (hu _ hu' eu) et
    exact Finset.disjoint_left.mp hd.2 hh.hits
      (Finset.mem_image_of_mem (fun j => opposite (f j)) (Finset.mem_attach _ i))
  have hC : C.card + 2*Q.card ≤ 2*P.card := unused_card hp pp hq pq sub
  have hD : D.card ≤ L.card := Finset.card_image_le.trans (by simp)
  have hL : L.card + A.card = Q.card := by
    rw [← ha.red_card pa,← hq.red_card pq]
    exact Finset.card_sdiff_add_card_eq_card sub'
  have := (cover_le hit).trans (Finset.card_union_le ..)
  have := Finset.card_union_le C (red P B)
  have := hp.red_card pp
  omega

end TuzaTriangleTransversal
