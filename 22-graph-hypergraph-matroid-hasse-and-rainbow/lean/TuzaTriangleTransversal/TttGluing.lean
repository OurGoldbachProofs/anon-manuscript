import TuzaTriangleTransversal.TttComponents

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {E D : Type} [DecidableEq E] [DecidableEq D]
variable {F H : Family E} {e : E} {n m : ℕ}

def Piece (F : Family E) (e : E) (n : ℕ) : Prop :=
  Proper F ∧ nu F = n ∧ tau F = 2*n ∧
  (∃ P ⊆ F, Packs P ∧ P.card = n ∧ e ∉ supp P) ∧
  ∃ C : Finset E, Hits C F ∧ C.card = 2*n ∧ e ∈ C

theorem Piece.rename (h : Piece F e n) {f : E → D} (inj : Function.Injective f) :
    Piece (renameEdges f F) (f e) n := by
  obtain ⟨hf,hn,ht,⟨P,sp,pp,ep,he⟩,⟨C,hc,ec,ce⟩⟩ := h
  obtain ⟨i,j⟩ := rename_invariant hf inj
  refine ⟨proper_rename f hf,i.trans hn,j.trans ht,?_,C.image f,hit_rename _ hc,
    (Finset.card_image_of_injective _ inj).trans ec,Finset.mem_image_of_mem _ ce⟩
  refine ⟨renameEdges f P,Finset.image_subset_image sp,(pack_rename inj).mpr pp,
    (Finset.card_image_of_injective _ (Finset.image_injective inj)).trans ep,?_⟩
  intro h
  obtain ⟨t,ht',het⟩ := mem_supp.mp h
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht'
  obtain ⟨x,hx,hxe⟩ := Finset.mem_image.mp het
  exact he (part_supp hu (inj hxe ▸ hx))

theorem four_piece : Piece four s(0,1) 1 := by
  have hf : Triangles four := four_eq.symm ▸ graph_tri (⊤ : SimpleGraph (Fin 4))
  refine ⟨hf.proper,four_exact.1,four_exact.2,?_,{s(0,1),s(2,3)},?_,by decide,by simp⟩
  · exact ⟨{face 0 2 3},by simp [four],by simp [Packs],by simp,by decide⟩
  · simp [Hits,four,face]

theorem five_piece : Piece five s(0,1) 2 := by
  have hf : Triangles five := five_eq.symm ▸ graph_tri (⊤ : SimpleGraph (Fin 5))
  refine ⟨hf.proper,five_exact.1,five_exact.2,?_,{s(0,1),s(2,3),s(2,4),s(3,4)},?_,
    by decide,by simp⟩
  · refine ⟨{face 0 2 3,face 1 2 4},by simp [five,Finset.insert_subset_iff],?_,by decide,by decide⟩
    apply Packs.add (by simp [Packs])
    simp [supp,face]
  · simp [Hits,five,face]

theorem glue_packing (hf : Proper F) (hh : Piece H e m)
    (h : supp F ∩ supp H ⊆ {e}) : nu (F ∪ H) = nu F + m := by
  obtain ⟨P,sp,pp,ep⟩ := maximum F
  obtain ⟨Q,sq,pq,eq,he⟩ := hh.2.2.2.1
  have hd : Disjoint (supp P) (supp Q) := by
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    have k := Finset.mem_singleton.mp (h (Finset.mem_inter.mpr
      ⟨supp_mono sp hx,supp_mono sq hx'⟩))
    exact he (k ▸ hx')
  have := joint_pack hf sp sq pp pq hd
  have := packing_union F H
  have := hh.2.1
  omega

theorem glued_pair (hf : Piece F e n) (hh : Piece H e m)
    (h : supp F ∩ supp H ⊆ {e}) :
    nu (F ∪ H) = n + m ∧ tau (F ∪ H) + 1 = 2*(n+m) := by
  refine ⟨by rw [glue_packing hf.1 hh h,hf.2.1],?_⟩
  have low := cover_union hf.1 hh.1
  have hi := Finset.card_le_card h
  rw [Finset.card_singleton] at hi
  obtain ⟨A,ha,ea,he⟩ := hf.2.2.2.2
  obtain ⟨B,hb,eb,he'⟩ := hh.2.2.2.2
  have := cover_le (joint_hit ha hb)
  have := Finset.card_union_add_card_inter A B
  have := Finset.card_pos.mpr (show (A ∩ B).Nonempty from ⟨e,Finset.mem_inter.mpr ⟨he,he'⟩⟩)
  have := hf.2.2.1
  have := hh.2.2.1
  omega

theorem glued_four {f g : Edge (Fin 4) → E} (hf : Function.Injective f)
    (hg : Function.Injective g) (he : f s(0,1) = g s(0,1))
    (h : supp (renameEdges f four) ∩ supp (renameEdges g four) ⊆ {f s(0,1)}) :
    nu (renameEdges f four ∪ renameEdges g four) = 2 ∧
    tau (renameEdges f four ∪ renameEdges g four) = 3 := by
  obtain ⟨a,b⟩ := glued_pair (four_piece.rename hf)
    (show Piece (renameEdges g four) (f s(0,1)) 1 by rw [he]; exact four_piece.rename hg) h
  exact ⟨a,by omega⟩

theorem glued_five {f g : Edge (Fin 5) → E} (hf : Function.Injective f)
    (hg : Function.Injective g) (he : f s(0,1) = g s(0,1))
    (h : supp (renameEdges f five) ∩ supp (renameEdges g five) ⊆ {f s(0,1)}) :
    nu (renameEdges f five ∪ renameEdges g five) = 4 ∧
    tau (renameEdges f five ∪ renameEdges g five) = 7 := by
  obtain ⟨a,b⟩ := glued_pair (five_piece.rename hf)
    (show Piece (renameEdges g five) (f s(0,1)) 2 by rw [he]; exact five_piece.rename hg) h
  exact ⟨a,by omega⟩

def NextPiece (F G : Family E) : Prop :=
  ∃ H e m, Piece H e m ∧ supp F ∩ supp H ⊆ {e} ∧ G = F ∪ H

theorem chain_strict (hf : Piece F e n) (hh : Piece H e m)
    (h : supp F ∩ supp H ⊆ {e}) {J : Family E}
    (hj : Relation.ReflTransGen NextPiece (F ∪ H) J) :
    Proper J ∧ tau J < 2*nu J := by
  induction hj with
  | refl =>
    have := glued_pair hf hh h
    exact ⟨proper_union hf.1 hh.1,by omega⟩
  | @tail A B _ h₁ ih =>
    obtain ⟨T,i,k,ht,hs,rfl⟩ := h₁
    obtain ⟨C,hc,ec⟩ := minimum ih.1
    obtain ⟨D,hd,ed,_⟩ := ht.2.2.2.2
    have := (cover_le (joint_hit hc hd)).trans (Finset.card_union_le ..)
    have := glue_packing ih.1 ht hs
    exact ⟨proper_union ih.1 ht.1,by omega⟩

end TuzaTriangleTransversal
