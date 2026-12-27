import TuzaTriangleTransversal.TttCut

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {E : Type} [DecidableEq E] {P F : Family E} {B t : Finset E}

theorem screen (hp : Packs P) (h : ∀ t ∈ P, (t ∩ B).card = 2) :
    (supp P ∩ B).card = 2 * P.card := by
  rw [supp,Finset.biUnion_inter, Finset.card_biUnion]
  · exact (Finset.sum_const_nat h).trans (Nat.mul_comm _ _)
  · intro i hi j hj hn
    exact (show Disjoint i j from hp hi hj hn).mono
      Finset.inter_subset_left Finset.inter_subset_left

theorem singleton_contact (h : Hits (supp P) F) (ht : t ∈ F)
    (hc : t.card = 3) (hb : (t ∩ B).card = 2)
    (hd : Disjoint t (supp P ∩ B)) : (t ∩ supp P).card = 1 := by
  have hh : t ∩ supp P ⊆ t \ B := by
    intro e he
    obtain ⟨a,b⟩ := Finset.mem_inter.mp he
    exact Finset.mem_sdiff.mpr ⟨a,fun c => Finset.disjoint_left.mp hd a
      (Finset.mem_inter.mpr ⟨b,c⟩)⟩
  have := Finset.card_le_card hh
  have := Finset.card_sdiff_add_card_inter t B
  have hx : (t ∩ supp P).Nonempty := by
    obtain ⟨e,ha,he⟩ := Finset.not_disjoint_iff.mp (h t ht)
    exact ⟨e,Finset.mem_inter.mpr ⟨ha,he⟩⟩
  have := Finset.card_pos.mpr hx
  omega

variable {V : Type} [DecidableEq V] {H : Family (Edge V)}

variable {P' A : Family (Edge V)}

theorem first_row (hf : Triangles H) (hs : P' ⊆ H) (hp : Packs P')
    (ep : P'.card = nu H) (ha : A ⊆ H) (pa : Packs A)
    (h : ∀ t ∈ A, (t ∩ supp P').card = 1) :
    tau H + A.card ≤ 3 * nu H := by
  have := book_bound hf hs hp ep ha pa (single_pairs hs hp (fun t ht => (hf t ht).size) h)
    hf (fun _ => maximum_hits hf.proper)
  rwa [ep] at this

theorem colored (hf : Triangles H) (B : Finset (Edge V))
    (hb : ∀ t ∈ H, (t ∩ B).card = 2) :
    56 * tau H ≤ 153 * nu H := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    obtain ⟨P,hs,hp,ep⟩ := maximum H
    rcases P.eq_empty_or_nonempty with e|⟨t,ht⟩
    · have := tripleBound hf
      rw [← ep,e,Finset.card_empty] at this
      omega
    let C := supp P ∩ B
    have ec := screen hp (fun x hx => hb x (hs hx))
    have he : rest H C ⊂ H := by
      refine (Finset.ssubset_iff_of_subset (rest_sub ..)).mpr ⟨t,hs ht,?_⟩
      intro h
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (t ∩ B).card by rw [hb t (hs ht)]; decide)
      obtain ⟨ha,hb'⟩ := Finset.mem_inter.mp hx
      exact Finset.disjoint_left.mp (mem_rest.mp h).2 ha
        (Finset.mem_inter.mpr ⟨part_supp ht ha,hb'⟩)
    have i := ih _ he (hf.sub he.1) (fun x hx => hb x (he.1 hx))
    obtain ⟨Q,hq,pq,eq⟩ := maximum (rest H C)
    have hrow := first_row hf hs hp ep (hq.trans he.1) pq (by
      intro J hj
      obtain ⟨hJ,hd⟩ := mem_rest.mp (hq hj)
      exact singleton_contact (maximum_hits hf.proper hs hp ep) hJ (hf J hJ).size (hb J hJ) hd)
    have hcut := cut_le hf.proper C
    change C.card = _ at ec
    omega

theorem colored_rows (hf : Triangles H) (B : Finset (Edge V))
    (hb : ∀ t ∈ H, (t ∩ B).card = 2) :
    ∃ c : ℕ, tau H + c ≤ 3 * nu H ∧
      56 * tau H ≤ 112 * nu H + 153 * c := by
  obtain ⟨P,hs,hp,ep⟩ := maximum H
  let C := supp P ∩ B
  have ec : C.card = 2 * P.card := screen hp (fun x hx => hb x (hs hx))
  have hr := rest_sub H C
  have i := colored (hf.sub hr) B (fun x hx => hb x (hr hx))
  obtain ⟨Q,hq,pq,eq⟩ := maximum (rest H C)
  refine ⟨Q.card, first_row hf hs hp ep (hq.trans hr) pq ?_,?_⟩
  · intro J hj
    obtain ⟨hJ,hd⟩ := mem_rest.mp (hq hj)
    exact singleton_contact (maximum_hits hf.proper hs hp ep) hJ (hf J hJ).size (hb J hJ) hd
  · have := cut_le hf.proper C
    omega

end TuzaTriangleTransversal
