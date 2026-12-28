import CaccettaHaggkvistFlagAlgebraSystems.ChcIndAnchor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace IndTwo

variable {V : Type} [Fintype V]

theorem three_blocks {X Y Z : Finset V} {v : V} (hX : v ∉ X) (hY : v ∉ Y)
    (hZ : v ∉ Z) (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
    X.card + Y.card + Z.card < Fintype.card V := by
  classical
  have hh : v ∉ (X ∪ Y) ∪ Z := by simp [hX,hY,hZ]
  have hc := (Finset.card_le_univ (insert v ((X ∪ Y) ∪ Z)))
  rw [Finset.card_insert_of_notMem hh, Finset.card_union_of_disjoint
    (Finset.disjoint_union_left.mpr ⟨hXZ,hYZ⟩), Finset.card_union_of_disjoint hXY] at hc
  exact hc

theorem four_blocks {X Y Z W : Finset V} {v : V} (hX : v ∉ X) (hY : v ∉ Y)
    (hZ : v ∉ Z) (hW : v ∉ W) (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) (hXW : Disjoint X W) (hYW : Disjoint Y W) (hZW : Disjoint Z W) :
    X.card + Y.card + Z.card + W.card < Fintype.card V := by
  classical
  have hh : v ∉ X ∪ Y := by simp [hX,hY]
  have hc := three_blocks hh hZ hW (Finset.disjoint_union_left.mpr ⟨hXZ,hYZ⟩)
    (Finset.disjoint_union_left.mpr ⟨hXW,hYW⟩) hZW
  rw [Finset.card_union_of_disjoint hXY] at hc
  exact hc

variable {A : V → V → Prop} {v s b : V}

theorem anchor_disjoint (ho : Oriented A) (hs : ∀ c, A s c → A c v) :
    Disjoint (out A v) (out A s) := by
  exact Finset.disjoint_left.mpr fun c hc hc' => ho (mem_out.mp hc) (hs c (mem_out.mp hc'))

theorem two_step_disjoint (ht : ¬ Triangle A) (hs : ∀ c, A s c → A c v) (e : A v b) :
    Disjoint (out A s) (out A b) := by
  exact Finset.disjoint_left.mpr fun c hc hc' =>
    ht ⟨v,b,c,e,mem_out.mp hc',hs c (mem_out.mp hc)⟩

theorem sink_disjoint (h : ∀ x ∈ out A v, ¬ A b x) : Disjoint (out A v) (out A b) :=
  Finset.disjoint_left.mpr fun x hx hx' => h x hx (mem_out.mp hx')

/-- The common successors of v and c avoid s in both directions, so
they induce a tournament. -/
theorem overlap_clique [DecidableEq V] (ho : Oriented A) (ht : ¬ Triangle A)
    (ha : alpha A ≤ 2) (hvs : CSS.gap A v s) (hs : ∀ c, A s c → A c v)
    {c : V} (ec : A s c) : Clique A (out A v ∩ out A c) := by
  apply clique_of_common_nonadjacent ha s
  intro y hy
  obtain ⟨hyv,hyc⟩ := Finset.mem_inter.mp hy
  have ev := mem_out.mp hyv
  exact ⟨fun he => hvs.2.1 (he ▸ ev),fun e => ho ev (hs y e),
    fun e => ht ⟨s,c,y,ec,mem_out.mp hyc,e⟩⟩

theorem overlap_sink_disjoint [DecidableEq V] (ho : Oriented A) (ht : ¬ Triangle A)
    (ha : alpha A ≤ 2) (hvs : CSS.gap A v s)
    (hn : ∀ w, CSS.gap A v w → ¬ A s w) {c x : V} (ec : A s c) (ex : A v x)
    (hx : ∀ y ∈ out A v ∩ out A c, ¬ A x y) : Disjoint (out A c) (out A x) := by
  classical
  refine Finset.disjoint_left.mpr fun y hy hy' => ?_
  have ey := mem_out.mp hy
  have exy := mem_out.mp hy'
  by_cases h : A v y
  · exact hx _ (Finset.mem_inter.mpr ⟨mem_out.mpr h,hy⟩) exy
  have hgap : CSS.gap A v y :=
    ⟨fun he => ho ex (he ▸ exy),h,fun e => ht ⟨v,x,y,ex,exy,e⟩⟩
  let T := Finset.univ.filter (CSS.gap A v)
  have hT : Clique A T := clique_of_common_nonadjacent ha v fun _ h' => (Finset.mem_filter.mp h').2
  have hne : y ≠ s := fun he => ho ec (he ▸ ey)
  have eys := (hT y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgap⟩) s
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvs⟩) hne).resolve_right (hn y hgap)
  exact ht ⟨s,c,y,ec,ey,eys⟩

theorem large_if_hit (ho : Oriented A) (ht : ¬ Triangle A) (ha : alpha A ≤ 2)
    (hvs : CSS.gap A v s) (hn : ∀ w, CSS.gap A v w → ¬ A s w)
    (hs : ∀ c, A s c → A c v) (eb : A v b) (ebs : A b s)
    {d : ℕ} (hd : MinOut A d) (hp : 0 < d) : 3 * d < Fintype.card V := by
  classical
  have hc := anchor_out_clique ho ht ha hs eb ebs
  obtain ⟨c,hc',hsink⟩ := tournament_sink ho ht hc (Finset.card_pos.mp (hp.trans_le (hd s)))
  have ec := mem_out.mp hc'
  have h2 : s ∉ out A s := fun h => ho.loopless s (mem_out.mp h)
  have h3 : s ∉ out A c := fun h => ho ec (mem_out.mp h)
  have hs' := hd s
  have hc'' := hd c
  by_cases he : (out A v ∩ out A c).Nonempty
  · obtain ⟨x,hx,hx'⟩ := tournament_sink ho ht (overlap_clique ho ht ha hvs hs ec) he
    obtain ⟨hxv,hxc⟩ := Finset.mem_inter.mp hx
    have ex := mem_out.mp hxv
    have h1 : s ∉ out A x := fun h => ht ⟨s,c,x,ec,mem_out.mp hxc,mem_out.mp h⟩
    have h := three_blocks h2 h3 h1 (sink_disjoint hsink) (two_step_disjoint ht hs ex)
      (overlap_sink_disjoint ho ht ha hvs hn ec ex hx')
    have hdx := hd x
    omega
  · have hVC : Disjoint (out A v) (out A c) := Finset.disjoint_left.mpr fun y hy hy' =>
      he ⟨y,Finset.mem_inter.mpr ⟨hy,hy'⟩⟩
    have h1 : s ∉ out A v := fun h => hvs.2.1 (mem_out.mp h)
    have h := three_blocks h1 h2 h3 (anchor_disjoint ho hs) hVC (sink_disjoint hsink)
    have hv := hd v
    omega

end IndTwo

end Chc
