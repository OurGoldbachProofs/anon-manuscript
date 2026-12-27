import TuzaTriangleTransversal.TttBooks
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {V : Type} [DecidableEq V]
variable {t u : Finset (Edge V)} {a b x y : V} {F H P : Family (Edge V)}

theorem corner (ht : Triangle t) (e : s(a,b) ∈ t) (f : s(a,x) ∈ t) (hn : b ≠ x) :
    t = face a b x := by
  obtain ⟨c,hab,hac,hbc,rfl⟩ := orient ht e
  simp only [mem_face,Sym2.eq_iff] at f
  have : c = x := by grind
  rw [this]

theorem crossing (ht : Triangle t) (e : s(a,x) ∈ t) (f : s(b,y) ∈ t)
    (hab : a ≠ b) (hay : a ≠ y) (hbx : b ≠ x) (hxy : x ≠ y) : False := by
  obtain ⟨c,_,_,_,rfl⟩ := orient ht e
  simp only [mem_face,Sym2.eq_iff] at f
  grind

theorem two_pages (ht : Triangle t) (hu : Triangle u) (hn : t ≠ u) (h : ¬ Disjoint t u) :
    ∃ e ∈ t, ∃ Q : Family (Edge V), Q.card ≤ 2 ∧ ∀ J, Triangle J →
      ¬ Disjoint J t → ¬ Disjoint J u → e ∉ J → J ∈ Q := by
  obtain ⟨e,he,he'⟩ := Finset.not_disjoint_iff.mp h
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨x,hab,hax,hbx,rfl⟩ := orient ht he
    obtain ⟨y,_,hay,hby,rfl⟩ := orient hu he'
    have hxy : x ≠ y := fun h' => hn (by rw [h'])
    refine ⟨s(a,b),he,{face a x y,face b x y},Finset.card_le_two,?_⟩
    intro J hj d d' ha
    obtain ⟨i,hi,hi'⟩ := Finset.not_disjoint_iff.mp d
    obtain ⟨j,hj',hj''⟩ := Finset.not_disjoint_iff.mp d'
    rcases mem_face.mp hi' with rfl|rfl|rfl
    · exact (ha hi).elim
    · rcases mem_face.mp hj'' with rfl|rfl|rfl
      · exact (ha hj').elim
      · exact Finset.mem_insert.mpr (.inl (corner hj hi hj' hxy))
      · exact (crossing hj hi hj' hab hay hbx hxy).elim
    · rcases mem_face.mp hj'' with rfl|rfl|rfl
      · exact (ha hj').elim
      · exact (crossing hj hi hj' hab.symm hby hax hxy).elim
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (corner hj hi hj' hxy)))

theorem intersecting_cover (hf : Triangles F)
    (hi : ∀ t ∈ F, ∀ u ∈ F, ¬ Disjoint t u) : tau F ≤ 2 := by
  by_cases h : ∃ t ∈ F, ∃ u ∈ F, t ≠ u
  · obtain ⟨t,ht,u,hu,ne⟩ := h
    obtain ⟨C,hc,hit⟩ := book_pair (hf t ht) (hf u hu) ne (hi t ht u hu)
    exact (cover_le (show Hits C F from
      fun j hj => hit j (hf j hj) (hi j hj t ht) (hi j hj u hu))).trans hc
  · rcases F.eq_empty_or_nonempty with rfl|⟨t,ht⟩
    · exact (cover_le (C := ∅) (by simp [Hits])).trans (by simp)
    obtain ⟨e,he⟩ := hf.proper t ht
    apply (cover_le (C := {e}) _).trans (by simp)
    intro j hj
    have : j = t := by
      by_contra hn
      exact h ⟨j,hj,t,ht,hn⟩
    subst j
    exact Finset.not_disjoint_iff.mpr ⟨_,he,by simp⟩

theorem private_group (hf : Triangles F) (sp : P ⊆ F) (pp : Packs P) (ep : P.card = nu F)
    (ht : t ∈ P) : ∀ i ∈ rest F (supp (P.erase t)), ∀ j ∈ rest F (supp (P.erase t)),
      ¬ Disjoint i j := by
  intro i hi j hj
  obtain ⟨hi',di⟩ := mem_rest.mp hi
  obtain ⟨hj',dj⟩ := mem_rest.mp hj
  exact cannot_double hf.proper sp pp ep ht hi' hj' di dj

theorem small_group (hf : Triangles F) (hs : H ⊆ F)
    (hi : ∀ t ∈ H, ∀ u ∈ H, ¬ Disjoint t u)
    (hd : ∀ e ∈ supp F, (F.filter (e ∈ ·)).card ≤ 3) : H.card ≤ 5 := by
  by_cases h : ∃ t ∈ H, ∃ u ∈ H, t ≠ u
  · obtain ⟨t,ht,u,hu,ne⟩ := h
    obtain ⟨e,he,Q,hq,hit⟩ := two_pages (hf t (hs ht)) (hf u (hs hu)) ne (hi t ht u hu)
    have hsub : H ⊆ F.filter (e ∈ ·) ∪ Q := by
      intro J hj
      by_cases hje : e ∈ J
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs hj,hje⟩)
      · exact Finset.mem_union_right _ (hit J (hf J (hs hj)) (hi J hj t ht) (hi J hj u hu) hje)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add (hd e (part_supp (hs ht) he)) hq))
  · have : H.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb => by
      by_contra hn
      exact h ⟨a,ha,b,hb,hn⟩)
    omega

theorem regular_count (hf : Triangles F) (hd : ∀ e ∈ supp F, (F.filter (e ∈ ·)).card = 3) :
    F.card ≤ 6 * nu F := by
  obtain ⟨P,sp,pp,ep⟩ := maximum F
  let M := supp P
  let k := fun t => (M ∩ t).card
  let L := F.filter (fun t => k t = 1)
  let I := fun t => (rest F (supp (P.erase t))).erase t
  have il : ∀ t ∈ P, (I t).card ≤ 4 := by
    intro t ht
    have h1 := small_group hf (rest_sub ..) (private_group hf sp pp ep ht)
      (fun e he => (hd e he).le)
    have h2 := Finset.card_erase_add_one (mem_rest.mpr ⟨sp ht,pp.away ht⟩)
    unfold I
    omega
  have hl : L ⊆ P.biUnion I := by
    intro t ht
    obtain ⟨ht',e⟩ := Finset.mem_filter.mp ht
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp e
    obtain ⟨hm,hxt⟩ := Finset.mem_inter.mp (show x ∈ M ∩ t by rw [hx]; simp)
    obtain ⟨r,hr,hxr⟩ := mem_supp.mp hm
    refine Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_erase.mpr ⟨?_,mem_rest.mpr ⟨ht',?_⟩⟩⟩
    · intro h
      subst r
      have htM : t ⊆ M := part_supp hr
      unfold k at e
      rw [Finset.inter_eq_right.mpr htM,(hf t ht').size] at e
      contradiction
    · refine Finset.disjoint_left.mpr fun y hy hy' => ?_
      have eq : y ∈ M ∩ t := Finset.mem_inter.mpr ⟨supp_mono (Finset.erase_subset ..) hy',hy⟩
      rw [hx,Finset.mem_singleton] at eq
      subst y
      exact Finset.disjoint_left.mp (pp.away hr) hxr hy'
  have cl : L.card ≤ P.card * 4 := (Finset.card_le_card hl).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ _ il))
  have he : ∑ t ∈ F, k t = M.card * 3 :=
    Finset.sum_card_inter (fun x hx => hd x (supp_mono sp hx))
  have hsum : ∑ t ∈ F, (2 + if t ∈ P then 1 else 0) ≤
      ∑ t ∈ F, (k t + if t ∈ L then 1 else 0) := by
    apply Finset.sum_le_sum
    intro t ht
    by_cases hp : t ∈ P
    · have hk : k t = 3 := by
        unfold k
        rw [Finset.inter_eq_right.mpr (part_supp hp),(hf t ht).size]
      simp [hk,hp]
    obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp (maximum_hits hf.proper sp pp ep t ht)
    have hpos : 0 < k t := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx',hx⟩⟩
    simp only [hp,L,Finset.mem_filter,ht, true_and,↓reduceIte]
    split <;> omega
  have sl : L ⊆ F := Finset.filter_subset ..
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,he,
    ← Finset.card_filter,← Finset.card_filter,Finset.filter_mem_eq_inter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sp, Finset.inter_eq_right.mpr sl,
    Finset.sum_const,smul_eq_mul] at hsum
  have hm : M.card = 3 * P.card := (hf.sub sp).total pp
  omega

end TuzaTriangleTransversal
