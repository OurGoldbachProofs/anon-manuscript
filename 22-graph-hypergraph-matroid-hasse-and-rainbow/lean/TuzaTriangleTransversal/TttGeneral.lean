import TuzaTriangleTransversal.TttColored

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {V : Type} [DecidableEq V]
variable {H F : Family (Edge V)} {B : Finset (Edge V)}

def twos (H : Family (Edge V)) (B : Finset (Edge V)) :=
  H.filter (fun t => (t ∩ B).card = 2)

theorem refine_pair (hf : Triangles H) (B : Finset (Edge V)) :
    ∃ R P, R ⊆ H ∧ Packs R ∧ P ⊆ twos H B ∧ Packs P ∧ P.card = nu (twos H B) ∧
      Disjoint (supp R) (supp P) ∧
      ∀ Z ⊆ twos H B, Packs Z → Z.card = nu (twos H B) →
        Disjoint (supp R) (supp Z) → Hits (supp Z) (rest H (supp R)) := by
  classical
  let T := twos H B
  let W := fun R => ∃ P ⊆ T, Packs P ∧ P.card = nu T ∧ Disjoint (supp R) (supp P)
  obtain ⟨P₀,hs,hp,ep⟩ := maximum T
  have hex : ((choices H).filter W).Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨mem_choices.mpr
      ⟨Finset.empty_subset _,by simp [Packs]⟩,P₀,hs,hp,ep,?_⟩⟩
    simp [supp]
  obtain ⟨R,hr,hrmax⟩ := Finset.exists_max_image _ Finset.card hex
  obtain ⟨hr',P,ps,pp,eP,hd⟩ := Finset.mem_filter.mp hr
  obtain ⟨sr,pr⟩ := mem_choices.mp hr'
  refine ⟨R,P,sr,pr,ps,pp,eP,hd,?_⟩
  intro Z sz pz ez dz t ht h
  obtain ⟨ht',d⟩ := mem_rest.mp ht
  have hn : t ∉ R := fun hm => (hf.sub sr).proper.self t hm d
  have hx := hrmax (insert t R) (Finset.mem_filter.mpr ⟨mem_choices.mpr
    ⟨Finset.insert_subset ht' sr,pr.add d⟩,Z,sz,pz,ez,by
      rw [supp_insert,Finset.disjoint_union_left]; exact ⟨h,dz⟩⟩)
  rw [Finset.card_insert_of_notMem hn] at hx
  omega

theorem last_rows (hf : Triangles H) (h : ∀ t ∈ H, 2 ≤ (t ∩ B).card) :
    ∃ c : ℕ, tau H + c ≤ 3 * nu H ∧
      56 * tau H + 56 * nu (twos H B) ≤ 168 * nu H + 153 * c := by
  obtain ⟨R,P,sr,pr,sp,pp,ep,hd,maxi⟩ := refine_pair hf B
  let W := rest H (supp R)
  let T := twos H B
  let C := supp P ∩ B
  let S := rest W C
  have sw : W ⊆ H := rest_sub ..
  have st : T ⊆ H := Finset.filter_subset ..
  have ss : S ⊆ W := rest_sub ..
  have hp := maxi P sp pp ep hd
  have cost : R.card + P.card ≤ nu H := by
    apply add_le hf.proper sr pr _ pp
    intro t ht
    exact mem_rest.mpr ⟨st (sp ht), (hd.symm.mono_left (part_supp ht))⟩
  have htwo : ∀ t ∈ S, (t ∩ B).card = 2 := by
    intro t ht
    obtain ⟨ht',d⟩ := mem_rest.mp ht
    have htH := sw ht'
    have he := (hf t htH).size
    have := h t htH
    have heq := Finset.card_sdiff_add_card_inter t B
    by_contra hn
    obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp (hp t ht')
    have hb : x ∈ B := by
      by_contra hh
      have := Finset.card_pos.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hx,hh⟩⟩
      omega
    exact Finset.disjoint_left.mp d hx (Finset.mem_inter.mpr ⟨hx',hb⟩)
  have sst : S ⊆ T := fun t ht => Finset.mem_filter.mpr ⟨sw (ss ht),htwo t ht⟩
  obtain ⟨Q,sq,pq,eq⟩ := maximum S
  have hpq : Pairs Q P := by
    apply single_pairs sp pp (fun t ht => (hf t (st ht)).size)
    intro t ht
    exact singleton_contact hp (ss (sq ht)) (hf t (sw (ss (sq ht)))).size (htwo t (sq ht))
      (mem_rest.mp (sq ht)).2
  have fw := hf.sub sw
  have hit : tau W + Q.card ≤ 3 * P.card := by
    obtain ⟨D,hD,hav⟩ := switch_cover (hf.sub (sp.trans st)) (hf.sub (sq.trans (ss.trans sw)))
      pp pq hpq (fun _ hr _ ht _ hu => pairs_unique (hf.sub st).proper sp pp ep (sq.trans sst)
        pq hr ht hu)
    have hits : Hits D W := by
      intro t ht hdt
      obtain ⟨Z,hz,pz,ez,dz⟩ := hav t (fw t ht) hdt
      have dd := supp_mono hz
      rw [supp_union] at dd
      exact maxi Z (hz.trans (Finset.union_subset sp (sq.trans sst))) pz (ez.trans ep)
        ((Finset.disjoint_union_right.mpr ⟨hd,rest_disj (sq.trans ss)⟩).mono_right dd) t ht dz
    exact (Nat.add_le_add_right (cover_le hits) _).trans hD
  have cs := colored (fw.sub ss) B htwo
  have cut₁ : tau H ≤ (supp R).card + tau W := cut_le hf.proper _
  have cut₂ : tau W ≤ C.card + tau S := cut_le fw.proper _
  have e₁ := (hf.sub sr).total pr
  have e₂ : C.card = 2 * P.card := screen pp (fun t ht => (Finset.mem_filter.mp (sp ht)).2)
  exact ⟨Q.card,by omega,by omega⟩

variable [Fintype V]

theorem general_rows (hf : Triangles F) :
    ∃ a b c : ℕ, a + b ≤ nu F ∧ tau F + a ≤ 3 * nu F ∧
      112 * tau F ≤ 168 * nu F + 280 * a + 153 * b ∧
      tau F + c ≤ 3 * nu F ∧ 56 * tau F + 56 * b ≤ 168 * nu F + 153 * c := by
  obtain ⟨O,so,po,eo⟩ := maximum F
  let L := supp O
  let X := F.filter (fun t => (t ∩ L).card = 1)
  obtain ⟨A,sa,pa,ea⟩ := maximum X
  have ax : A ⊆ F := sa.trans (Finset.filter_subset ..)
  have row := first_row hf so po eo ax pa (fun _ ht => (Finset.mem_filter.mp (sa ht)).2)
  let H := rest F (supp A)
  let B := L \ supp A
  have sh : H ⊆ F := rest_sub ..
  have hh := hf.sub sh
  have hblue : ∀ t ∈ H, 2 ≤ (t ∩ B).card := by
    intro t ht
    obtain ⟨ht',d⟩ := mem_rest.mp ht
    have eq : t ∩ B = t ∩ L := by
      ext x
      simp only [B, Finset.mem_inter,Finset.mem_sdiff]
      have : x ∈ t → x ∉ supp A := fun hx => Finset.disjoint_left.mp d hx
      tauto
    rw [eq]
    have hn : (t ∩ L).card ≠ 1 := fun h =>
      maximum_hits (hf.proper.sub (Finset.filter_subset ..)) sa pa ea t
        (Finset.mem_filter.mpr ⟨ht',h⟩) d
    have he := maximum_hits hf.proper so po eo t ht'
    have hp : 0 < (t ∩ L).card := Finset.card_pos.mpr (by
      obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp he
      exact ⟨x,Finset.mem_inter.mpr ⟨hx,hy⟩⟩)
    omega
  have count : A.card + nu H ≤ nu F := by
    obtain ⟨P,sp,pp,ep⟩ := maximum H
    rw [← ep]
    exact add_le hf.proper ax pa sp pp
  have count' : nu (twos H B) ≤ nu H := by
    obtain ⟨P,sp,pp,ep⟩ := maximum (twos H B)
    rw [← ep]
    exact pack_le (sp.trans (Finset.filter_subset ..)) pp
  have hB : B.card + A.card = 3 * nu F := by
    have card : (L ∩ supp A).card = A.card := by
      rw [Finset.inter_comm,supp,Finset.biUnion_inter,Finset.card_biUnion]
      · simpa using Finset.sum_const_nat (s := A) (f := fun t => (id t ∩ L).card)
          (m := 1) (fun t ht => (Finset.mem_filter.mp (sa ht)).2)
      · intro i hi j hj hn
        exact (show Disjoint i j from pa hi hj hn).mono
          Finset.inter_subset_left Finset.inter_subset_left
    rw [← card,show B = L \ supp A from rfl,Finset.card_sdiff_add_card_inter]
    exact ((hf.sub so).total po).trans (by rw [eo])
  obtain ⟨c,hc,hs⟩ := last_rows hh hblue
  have co : 2 * tau H ≤ B.card + tau (twos H B) := cutMixed hh B hblue
  have col := colored (H := twos H B) (hh.sub (Finset.filter_subset ..)) B
    (fun _ ht => (Finset.mem_filter.mp ht).2)
  have hd : tau F ≤ (supp A).card + tau H := cut_le hf.proper _
  rw [(hf.sub ax).total pa] at hd
  exact ⟨A.card,nu (twos H B),c,by omega,row,by omega,by omega,by omega⟩

theorem general (hf : Triangles F) : 53929 * tau F ≤ 152379 * nu F := by
  obtain ⟨a,b,c,_,h₁,h₂,h₃,h₄⟩ := general_rows hf
  omega

theorem graph_bound (G : SimpleGraph V) :
    53929 * tau (graphFamily G) ≤ 152379 * nu (graphFamily G) :=
  general (graph_tri G)

end TuzaTriangleTransversal
