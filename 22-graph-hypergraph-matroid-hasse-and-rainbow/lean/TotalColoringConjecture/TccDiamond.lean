import TotalColoringConjecture.TccAlternating

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

theorem diamond {A B C D : Finset ℕ} (a : 2 ≤ A.card) (b : 3 ≤ B.card)
    (c : 3 ≤ C.card) (d : 2 ≤ D.card) :
    ∃ i ∈ A, ∃ j ∈ B, ∃ k ∈ C, ∃ l ∈ D,
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  have pick : ∃ i ∈ A, ∃ l ∈ D, 2 ≤ (B \ {i,l}).card := by
    by_cases w : ∃ i ∈ A, i ∈ D
    · obtain ⟨i,t,u⟩ := w
      exact ⟨i,t,i,u,atLeast (by simp; omega)⟩
    push Not at w
    have r : 4 ≤ (A ∪ D).card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr w)]
      omega
    obtain ⟨x,hx,_⟩ := other a 0
    obtain ⟨y,hy,_⟩ := other d 0
    by_cases z : 4 ≤ B.card
    · exact ⟨x,hx,y,hy,atLeast (by have := @Finset.card_le_two ℕ _ x y; omega)⟩
    obtain ⟨u,p,q⟩ := chooseOutside (A ∪ D) B (by omega)
    rcases Finset.mem_union.mp p with t|t
    · refine ⟨u,t,y,hy,?_⟩
      have e : B \ {u,y} = B \ {y} := by ext i; simp; grind
      rw [e]
      exact atLeast (by rw [Finset.card_singleton]; omega)
    · refine ⟨x,hx,u,t,?_⟩
      have e : B \ {x,u} = B \ {x} := by ext i; simp; grind
      rw [e]
      exact atLeast (by rw [Finset.card_singleton]; omega)
  obtain ⟨i,ia,l,ld,t⟩ := pick
  obtain ⟨k,kc,r⟩ := chooseOutside C {i,l} (by have := @Finset.card_le_two ℕ _ i l; omega)
  obtain ⟨j,h,jk⟩ := other t k
  obtain ⟨jb,n⟩ := Finset.mem_sdiff.mp h
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at r n
  exact ⟨i,ia,j,jb,k,kc,l,ld,Ne.symm n.1,Ne.symm r.1,jk.symm,n.2,r.2⟩

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y z : V}

noncomputable def avoid (G : SimpleGraph V) (x : V) (v : V → ℕ) :=
  (nb G x).image v

theorem forbid (G : SimpleGraph V) (x : V) (v : V → ℕ) : (avoid G x v).card ≤ deg G x :=
  Finset.card_image_le

theorem skip {v : V → ℕ} {a : ℕ} (q : a ∉ avoid G x v) (h : G.Adj x y) : a ≠ v y :=
  fun r => q (Finset.mem_image.mpr ⟨y,memnb.mpr h,r.symm⟩)

theorem fourPath (L : Lists V 8) (xy : G.Adj x y) (yz : G.Adj y z) (xz : x ≠ z)
    (dx : deg G x = 4) (dy : deg G y = 4) (dz : deg G z = 4)
    (t : FromLists (cut (cut G x y) y z) L) : FromLists G L := by
  classical
  let H := cut G x y
  let J := cut H y z
  have h : H.Adj y z := ⟨yz,by simp [Pair,xz.symm,xy.ne.symm]⟩
  have jx : ∀ ⦃u⦄, H.Adj x u → J.Adj x u := fun _ p =>
    ⟨p,by simp [Pair,xy.ne,xz]⟩
  have hx : deg H x = 3 := by unfold H; have := (cut_degree xy).1; omega
  have hy : deg H y = 3 := by unfold H; have := (cut_degree xy).2; omega
  have jy : deg J y = 2 := by unfold J; have := (cut_degree h).1; omega
  have jz : deg J z ≤ 3 := by
    have := (cut_degree h).2
    have := deg_mono (cut_lt xy).le z
    change deg (cut H y z) z ≤ 3
    unfold H at *
    omega
  obtain ⟨v,e,p,hv,he⟩ := t
  let U := avoid H x (e x)
  let W := avoid J y (e y)
  let X := avoid H x v
  let Y := avoid H y v
  let Z := insert (v z) (avoid J z (e z))
  have u : U.card ≤ 3 := (forbid _ _ _).trans hx.le
  have w : W.card ≤ 2 := (forbid _ _ _).trans jy.le
  have ax : X.card ≤ 3 := (forbid _ _ _).trans hx.le
  have ay : Y.card ≤ 3 := (forbid _ _ _).trans hy.le
  have az : Z.card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((forbid _ _ _).trans jz) 1)
  have card : ∀ {A B C : Finset ℕ} {l m n : ℕ}, A.card ≤ l → B.card ≤ m →
      8 ≤ C.card → l+m+n ≤ 8 → n ≤ (C \ (A ∪ B)).card := by
    intro A B C l m n r s t g
    apply atLeast
    have := Finset.card_union_le A B
    omega
  obtain ⟨i,ia,j,jb,k,kc,l,ld,ij,ik,jk,jl,kl⟩ := diamond
    (card ax u (L.vs x) (by decide)) (card ay w (L.vs y) (by decide))
    (card u w (L.es x y) (by decide)) (card w az (L.es y z) (by decide))
  simp only [Finset.mem_sdiff,Finset.mem_union,not_or] at ia jb kc ld
  have zl : v z ≠ l := fun r => ld.2.2 (Finset.mem_insert.mpr (.inl r.symm))
  have ll : l ∉ avoid J z (e z) := fun r => ld.2.2 (Finset.mem_insert_of_mem r)
  let f := patch e y z l
  let g := patch f x y k
  have ef : EdgeProper H f := insertEdge ⟨p.sym,p.inj⟩
    (fun _ a => skip ld.2.1 a) (fun _ a => skip ll a)
  have eg : EdgeProper G g := by
    apply insertEdge ef
    · intro b r
      unfold f
      rw [kept e l (jx r).2]
      exact skip kc.2.1 r
    intro b r
    unfold f
    by_cases s : Pair y z y b
    · rw [patched e l s]; exact kl
    rw [kept e l s]
    exact skip kc.2.2 ⟨r,s⟩
  let v' := fun a => if a = x then i else if a = y then j else v a
  have vx : v' x = i := by simp [v']
  have vy : v' y = j := by simp [v',xy.ne.symm]
  have sideX : ∀ a, G.Adj x a → i ≠ v' a := by
    intro a r
    by_cases q : a = y
    · rw [q,vy]; exact ij
    simpa [v',r.ne.symm,q] using skip ia.2.1 (show H.Adj x a from
      ⟨r,by simp [Pair,xy.ne,q]⟩)
  have sideY : ∀ a, G.Adj y a → j ≠ v' a := by
    intro a r
    by_cases q : a = x
    · rw [q,vx]; exact ij.symm
    simpa [v',r.ne.symm,q] using skip jb.2.1 (show H.Adj y a from
      ⟨r,by simp [Pair,xy.ne.symm,q]⟩)
  refine ⟨v',g,⟨eg.sym,?_,?_,eg.inj⟩,?_,?_⟩
  · intro a b r
    by_cases ax : a = x
    · subst a; rw [vx]; exact sideX _ r
    by_cases ay : a = y
    · subst a; rw [vy]; exact sideY _ r
    by_cases bx : b = x
    · subst b; rw [vx]; exact (sideX _ r.symm).symm
    by_cases by' : b = y
    · subst b; rw [vy]; exact (sideY _ r.symm).symm
    simp only [v',ite_eq_right ax,ite_eq_right ay,ite_eq_right bx,ite_eq_right by']
    exact p.vert ⟨⟨r,by simp [Pair,ax,ay]⟩,by simp [Pair,ay,by']⟩
  · intro a b r
    unfold g
    by_cases s : Pair x y a b
    · rw [patched f k s]
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rwa [vx]
      · rwa [vy]
    rw [kept f k s]
    unfold f
    by_cases m : Pair y z a b
    · rw [patched e l m]
      rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rwa [vy]
      · simpa [v',xz.symm,yz.ne.symm] using zl
    rw [kept e l m]
    have t : J.Adj a b := ⟨⟨r,s⟩,m⟩
    by_cases u : a = x
    · subst a; rw [vx]; exact skip ia.2.2 t.1
    by_cases o : a = y
    · subst a; rw [vy]; exact skip jb.2.2 t
    simpa [v',u,o] using p.inc t
  · intro a
    unfold v'
    split
    · subst a; exact ia.1
    split
    · subst a; exact jb.1
    exact hv a
  intro a b r
  unfold g
  by_cases s : Pair x y a b
  · rw [patched f k s]
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact kc.1
    · rw [L.sym]; exact kc.1
  rw [kept f k s]
  unfold f
  by_cases m : Pair y z a b
  · rw [patched e l m]
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ld.1
    · rw [L.sym]; exact ld.1
  rw [kept e l m]
  exact he ⟨⟨r,s⟩,m⟩

end TotalColoringConjecture
