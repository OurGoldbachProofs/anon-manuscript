import TuzaTriangleTransversal.TttThird
import TuzaTriangleTransversal.TttRandom

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {V : Type} [DecidableEq V] [Fintype V]
variable {H F : Family (Edge V)} {B : Finset (Edge V)}

theorem residual_rows (hf : Triangles H) (hb : 0 < B.card) (h : ∀ t ∈ H, 2 ≤ (t ∩ B).card) :
    ∃ b c d l r m : ℕ, b = nu (twos H B) ∧ m ≤ nu H ∧
      8*tau H + 8*c + 1 ≤ 4*B.card + 12*b + 3*l ∧
      tau H + c + d ≤ 3*m ∧ 4*tau H + 4*b + l + r ≤ 12*m + 9*c + 6*d := by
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
  have fw := hf.sub sw
  have ft : Bicolor T B := ⟨hf.sub st,fun _ ht => (Finset.mem_filter.mp ht).2⟩
  have st' : S ⊆ rest T (blue P B) :=
    fun _ ht => mem_rest.mpr ⟨sst ht,(mem_rest.mp ht).2⟩
  have fp := ft.sub sp
  have comb := fp.red_card pp
  have hr := unused_card fp pp (ft.sub (sq.trans sst)) pq
    (red_residual ft (maximum_hits ft.1.proper sp pp ep) (sq.trans st'))
  obtain ⟨L,hL,hv,hmiss⟩ := book_turns ft sp pp ep st' sq pq
  have rnd := random_turns hf h hb
    (show unusedBlue P Q B ⊆ B from Finset.inter_subset_right)
    (show Disjoint (red P B) B from Finset.sdiff_disjoint) hv hmiss
  obtain ⟨A,sa,pa,ea⟩ := maximum (rest S (blue Q B))
  have hs := triple_pages ft fw sp pp ep (by
    intro Z sz pz ez
    have sq' := sq.trans ss
    have sa' := (sa.trans (rest_sub ..)).trans ss
    have sz' := sz.trans (Finset.union_subset (Finset.union_subset sp (sq.trans sst))
      ((sa.trans (rest_sub ..)).trans sst))
    apply maxi Z sz' pz ez
    apply Disjoint.mono_right (supp_mono sz)
    rw [supp_union,supp_union,Finset.disjoint_union_right,Finset.disjoint_union_right]
    exact ⟨⟨hd,rest_disj sq'⟩,rest_disj sa'⟩) st' sq pq eq sa pa
  have hS := ft.sub sst
  have ca := colored_first hS sq pq eq sa pa
  have cb := colored_eight (hS.sub (rest_sub ..)) sa pa ea
  have cc := cut_le hS.1.proper (blue Q B)
  have chi : (blue Q B).card = 2 * Q.card := screen pq (hS.sub sq).2
  have cut₁ : tau H ≤ (supp R).card + tau W := cut_le hf.proper _
  have cut₂ : tau W ≤ C.card + tau S := cut_le fw.proper _
  have e₁ := (hf.sub sr).total pr
  have e₂ : C.card = 2 * P.card := screen pp (fun t ht => (Finset.mem_filter.mp (sp ht)).2)
  refine ⟨P.card,Q.card,A.card,(lone Q S B).card,
    (lone A (rest S (blue Q B)) B).card,R.card + P.card,ep,cost,?_,?_,?_⟩ <;> omega

theorem wang_rows (hf : Triangles F) (hn : 0 < nu F) :
    ∃ a b c d l r i : ℕ, tau F + a ≤ 3*nu F ∧
      8*tau F + 8*c + 1 ≤ 12*nu F + 20*a + 12*b + 3*l ∧
      tau F + c + d + 3*i ≤ 3*nu F ∧ 4*tau F + 4*b + l + r + 12*i ≤ 12*nu F + 9*c + 6*d := by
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
  obtain ⟨b,c,d,l,r,m,_,hm,h₁,h₂,h₃⟩ := residual_rows hh (B := B) (by omega) hblue
  have hd : tau F ≤ (supp A).card + tau H := cut_le hf.proper _
  rw [(hf.sub ax).total pa] at hd
  exact ⟨A.card,b,c,d,l,r,nu F - (A.card+m),row,by omega,by omega,by omega⟩

theorem wang_strict (hf : Triangles F) (hn : 0 < nu F) :
    59*tau F + 1 ≤ 165*nu F := by
  obtain ⟨a,b,c,d,l,r,i,h₁,h₂,h₃,h₄⟩ := wang_rows hf hn
  have : 59*tau F + 1 + d + 3*r + 93*i ≤ 165*nu F := by omega
  omega

theorem wang (hf : Triangles F) : 59*tau F ≤ 165*nu F := by
  by_cases h : 0 < nu F
  · have := wang_strict hf h
    omega
  have := tripleBound hf
  omega

theorem wang_graph (G : SimpleGraph V) :
    59*tau (graphFamily G) ≤ 165*nu (graphFamily G) := wang (graph_tri G)

theorem wang_saddle :
    ∃ n t a b c d l : ℕ, 0 < n ∧ 59*t = 165*n ∧ a + b ≤ n ∧ d ≤ c ∧ c ≤ b ∧ l ≤ c ∧
      t + a = 3*n ∧ 8*t + 8*c = 12*n + 20*a + 12*b + 3*l ∧
      t + c + d = 3*n ∧ 4*t + 4*b + l = 12*n + 9*c + 6*d := by
  exact ⟨59,165,12,39,12,0,0,by decide⟩

end TuzaTriangleTransversal
