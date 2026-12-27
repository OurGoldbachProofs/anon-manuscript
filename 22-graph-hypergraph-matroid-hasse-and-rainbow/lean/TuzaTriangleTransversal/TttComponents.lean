import Mathlib.Data.Finset.Preimage
import TuzaTriangleTransversal.TttExtremal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {E D : Type} [DecidableEq E] [DecidableEq D]
variable {F H : Family E}

theorem joint_pack (hf : Proper F) {P Q : Family E} (sp : P ⊆ F) (sq : Q ⊆ H)
    (pp : Packs P) (pq : Packs Q) (hd : Disjoint (supp P) (supp Q)) :
    P.card + Q.card ≤ nu (F ∪ H) := by
  rw [← Finset.card_union_of_disjoint (proper_disjoint (hf.sub sp) hd)]
  exact pack_le (Finset.union_subset_union sp sq) (pp.join pq hd)

theorem joint_hit {A B : Finset E} (ha : Hits A F) (hb : Hits B H) :
    Hits (A ∪ B) (F ∪ H) := by
  intro t ht h
  rcases Finset.mem_union.mp ht with h'|h'
  · exact ha t h' (h.mono_right Finset.subset_union_left)
  · exact hb t h' (h.mono_right Finset.subset_union_right)

theorem packing_union (F H : Family E) : nu (F ∪ H) ≤ nu F + nu H := by
  obtain ⟨P,sp,pp,ep⟩ := maximum (F ∪ H)
  have h₁ := pack_le (show P ∩ F ⊆ F from Finset.inter_subset_right)
    (pp.sub Finset.inter_subset_left)
  have h₂ := pack_le (show P \ F ⊆ H from fun t ht =>
    (Finset.mem_union.mp (sp (Finset.mem_sdiff.mp ht).1)).resolve_left (Finset.mem_sdiff.mp ht).2)
    (pp.sub Finset.sdiff_subset)
  have := Finset.card_sdiff_add_card_inter P F
  omega

theorem proper_union (hf : Proper F) (hh : Proper H) : Proper (F ∪ H) :=
  fun t ht => (Finset.mem_union.mp ht).elim (hf t) (hh t)

theorem cover_union (hf : Proper F) (hh : Proper H) :
    tau F + tau H ≤ tau (F ∪ H) + (supp F ∩ supp H).card := by
  obtain ⟨C,hc,e⟩ := minimum (proper_union hf hh)
  have h : ∀ T ⊆ F ∪ H, tau T ≤ (C ∩ supp T).card := by
    intro T hs
    apply cover_le
    intro t ht
    obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp (hc t (hs ht))
    exact Finset.not_disjoint_iff.mpr ⟨x,hx,Finset.mem_inter.mpr ⟨hy,part_supp ht hx⟩⟩
  have hu : C ∩ supp F ∪ C ∩ supp H ⊆ C :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hi : (C ∩ supp F) ∩ (C ∩ supp H) ⊆ supp F ∩ supp H :=
    Finset.inter_subset_inter Finset.inter_subset_right Finset.inter_subset_right
  rw [← e]
  refine (Nat.add_le_add (h F Finset.subset_union_left) (h H Finset.subset_union_right)).trans ?_
  rw [← Finset.card_union_add_card_inter]
  exact Nat.add_le_add (Finset.card_le_card hu) (Finset.card_le_card hi)

theorem separate (hf : Proper F) (hh : Proper H) (hd : Disjoint (supp F) (supp H)) :
    nu (F ∪ H) = nu F + nu H ∧ tau (F ∪ H) = tau F + tau H := by
  obtain ⟨P,sp,pp,ep⟩ := maximum F
  obtain ⟨Q,sq,pq,eq⟩ := maximum H
  obtain ⟨A,ha,ea⟩ := minimum hf
  obtain ⟨B,hb,eb⟩ := minimum hh
  have hlo := joint_pack hf sp sq pp pq (hd.mono (supp_mono sp) (supp_mono sq))
  have h := cover_union hf hh
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty] at h
  have := (cover_le (joint_hit ha hb)).trans (Finset.card_union_le ..)
  exact ⟨(packing_union F H).antisymm (by omega),by omega⟩

def renameEdges (f : E → D) (F : Family E) : Family D := F.image (Finset.image f)

omit [DecidableEq E] in
theorem proper_rename (f : E → D) (hf : Proper F) : Proper (renameEdges f F) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
  exact (hf _ hu).image f

omit [DecidableEq E] in
theorem hit_rename (f : E → D) {C : Finset E} (hc : Hits C F) :
    Hits (C.image f) (renameEdges f F) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨e,he,he'⟩ := Finset.not_disjoint_iff.mp (hc u hu)
  exact Finset.not_disjoint_iff.mpr ⟨_,Finset.mem_image_of_mem f he,Finset.mem_image_of_mem f he'⟩

omit [DecidableEq E] in
theorem pack_rename {f : E → D} (h : Function.Injective f) :
    Packs (renameEdges f F) ↔ Packs F := by
  constructor
  · intro p a ha b hb ne
    have hd : Disjoint (a.image f) (b.image f) :=
      p (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)
        (fun eq => ne (Finset.image_injective h eq))
    exact Finset.disjoint_left.mpr fun e he he' =>
      Finset.disjoint_left.mp hd (Finset.mem_image_of_mem f he) (Finset.mem_image_of_mem f he')
  · intro p a ha b hb ne
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp he'
    exact Finset.disjoint_left.mp (show Disjoint u v from
      p hu hv (fun a => ne (by rw [a]))) hx (h eq ▸ hy)

omit [DecidableEq E] in
theorem rename_invariant (hf : Proper F) {f : E → D} (h : Function.Injective f) :
    nu (renameEdges f F) = nu F ∧ tau (renameEdges f F) = tau F := by
  classical
  obtain ⟨P,sp,pp,ep⟩ := maximum F
  obtain ⟨Q,sq,pq,eq⟩ := maximum (renameEdges f F)
  obtain ⟨A,ha,ea⟩ := minimum hf
  obtain ⟨B,hb,eb⟩ := minimum (proper_rename f hf)
  let R := F.filter (fun t => t.image f ∈ Q)
  have hr : renameEdges f R = Q := by
    ext t
    constructor
    · intro ht
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
      exact (Finset.mem_filter.mp hu).2
    · intro ht
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (sq ht)
      exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,ht⟩,rfl⟩
  have hlo := pack_le (Finset.image_subset_image (f := Finset.image f) sp) ((pack_rename h).mpr pp)
  rw [Finset.card_image_of_injective _ (Finset.image_injective h)] at hlo
  have hhi := pack_le (show R ⊆ F from Finset.filter_subset ..)
    ((pack_rename h).mp (hr.symm ▸ pq))
  have ec : Q.card = R.card := hr ▸ Finset.card_image_of_injective _ (Finset.image_injective h)
  have huc := (cover_le (hit_rename f ha)).trans Finset.card_image_le
  let C := B.preimage f h.injOn
  have hC : Hits C F := by
    intro t ht
    obtain ⟨e,he,he'⟩ := Finset.not_disjoint_iff.mp (hb _ (Finset.mem_image_of_mem _ ht))
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    exact Finset.not_disjoint_iff.mpr ⟨x,hx,Finset.mem_preimage.mpr he'⟩
  have hcs : C.image f ⊆ B := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_preimage.mp hy
  have hcc := Finset.card_le_card hcs
  rw [Finset.card_image_of_injective _ h] at hcc
  have hcot := cover_le hC
  change P.card ≤ nu (renameEdges f F) at hlo
  exact ⟨by omega,by omega⟩

variable {I V : Type} [DecidableEq I] [DecidableEq V]

def layer (i : I) : Edge V → Edge (I × V) := Sym2.map (fun x => (i,x))

def copies (S : Finset I) (F : Family (Edge V)) :=
  S.biUnion (fun i => renameEdges (layer i) F)

theorem copies_exact (S : Finset I) {J : Family (Edge V)} (h : Proper J) :
    Proper (copies S J) ∧ nu (copies S J) = S.card * nu J ∧ tau (copies S J) = S.card * tau J := by
  induction S using Finset.induction_on with
  | empty =>
    have he : copies (∅ : Finset I) J = ∅ := by simp [copies]
    rw [he]
    have h₀ : Proper (∅ : Family (Edge (I × V))) := by simp [Proper]
    have h₁ := nu_le_tau h₀
    have h₂ := cover_le (show Hits (∅ : Finset (Edge (I × V))) ∅ by simp [Hits])
    simp at h₂
    simp [h₀,h₂,Nat.eq_zero_of_le_zero (h₁.trans (le_of_eq h₂))]
  | @insert i S hi ih =>
    have inj : Function.Injective (layer i : Edge V → Edge (I × V)) :=
      Sym2.map.injective (fun _ _ e => (Prod.mk.inj e).2)
    have hd : Disjoint (supp (renameEdges (layer i) J)) (supp (copies S J)) := by
      refine Finset.disjoint_left.mpr fun e he he' => ?_
      obtain ⟨t,ht,he₁⟩ := mem_supp.mp he
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨u,hu,he₂⟩ := mem_supp.mp he'
      obtain ⟨j,hj,hju⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hju
      obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp he₂
      have : j = i := by
        induction x using Sym2.ind with
        | _ a b =>
          induction y using Sym2.ind with
          | _ c d =>
            simp only [layer,Sym2.map_mk,Sym2.eq_iff,Prod.mk.injEq] at eq
            tauto
      exact hi (this ▸ hj)
    have hcomp := separate (proper_rename _ h) ih.1 hd
    have inv := rename_invariant h inj
    rw [show copies (insert i S) J = renameEdges (layer i) J ∪ copies S J from
      Finset.biUnion_insert,Finset.card_insert_of_notMem hi,hcomp.1,hcomp.2,
      inv.1,inv.2,ih.2.1,ih.2.2]
    exact ⟨proper_union (proper_rename _ h) ih.1, by rw [Nat.add_mul,one_mul,add_comm],
      by rw [Nat.add_mul,one_mul,add_comm]⟩

theorem copies_four (r : ℕ) :
    nu (copies (Finset.univ : Finset (Fin r)) four) = r ∧
    tau (copies (Finset.univ : Finset (Fin r)) four) = 2 * r := by
  have hf : Triangles four := four_eq.symm ▸ graph_tri (⊤ : SimpleGraph (Fin 4))
  simpa [four_exact.1,four_exact.2,Nat.mul_comm] using
    (copies_exact (Finset.univ : Finset (Fin r)) hf.proper).2

theorem copies_five (r : ℕ) :
    nu (copies (Finset.univ : Finset (Fin r)) five) = 2 * r ∧
    tau (copies (Finset.univ : Finset (Fin r)) five) = 4 * r := by
  have hf : Triangles five := five_eq.symm ▸ graph_tri (⊤ : SimpleGraph (Fin 5))
  simpa [five_exact.1,five_exact.2,Nat.mul_comm] using
    (copies_exact (Finset.univ : Finset (Fin r)) hf.proper).2

end TuzaTriangleTransversal
