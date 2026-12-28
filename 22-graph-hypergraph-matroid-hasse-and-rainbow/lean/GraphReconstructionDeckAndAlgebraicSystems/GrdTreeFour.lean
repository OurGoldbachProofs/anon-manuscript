import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeMetric
import GraphReconstructionDeckAndAlgebraicSystems.GrdTreePieces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G : SimpleGraph V} {x y z w : V}

theorem treeFour (ht : G.IsTree) (x y z w : V) :
    G.dist x y + G.dist z w ≤ max (G.dist x z + G.dist y w) (G.dist x w + G.dist y z) := by
  induction n : G.dist x y using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    by_cases h : y = x
    · subst y
      have e := ht.connected.dist_triangle (u := z) (v := x) (w := w)
      rw [SimpleGraph.dist_comm (u := z) (v := x)] at e
      rw [SimpleGraph.dist_self] at n
      omega
    obtain ⟨a,ha,hr,hle⟩ := treeDistance_first ht.connected h
    have step (t : V) : G.dist x t = G.dist a t + 1 ∨
        G.dist y t = G.dist x y + G.dist x t := by
      by_cases he : t = x
      · right
        rw [he,SimpleGraph.dist_self,add_zero,SimpleGraph.dist_comm]
      by_cases hs : (treeCut G x).Reachable a t
      · exact .inl (treeMetricStep ht ha he hs)
      right
      rw [treeDistance_split ht.connected (show ¬(treeCut G x).Reachable y t from
        fun e => hs (hr.trans e)),SimpleGraph.dist_comm (u := y) (v := x)]
    have e := ht.connected.dist_triangle (u := z) (v := x) (w := w)
    rw [SimpleGraph.dist_comm (u := z) (v := x)] at e
    rcases step z with hz|hz
    · rcases step w with hw|hw
      · have h₁ := ih (G.dist a y) (by omega) a rfl
        have h₂ := treeMetricStep ht ha h hr
        omega
      · omega
    · omega

variable [Fintype V]

noncomputable def treeE (G : SimpleGraph V) (x : V) : ℕ := Finset.univ.sup (G.dist x)

noncomputable def treeD (G : SimpleGraph V) : ℕ := Finset.univ.sup (treeE G)

theorem treeE_le (G : SimpleGraph V) (x : V) : treeE G x ≤ treeD G :=
  Finset.le_sup (Finset.mem_univ _)

theorem treeDist_le (G : SimpleGraph V) (x y : V) : G.dist x y ≤ treeE G x :=
  Finset.le_sup (Finset.mem_univ _)

theorem treeBound (G : SimpleGraph V) (x y : V) : G.dist x y ≤ treeD G :=
  (treeDist_le G x y).trans (treeE_le G x)

theorem treeE_attain (G : SimpleGraph V) (x : V) : ∃ y, G.dist x y = treeE G x := by
  have : Nonempty V := ⟨x⟩
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image Finset.univ (G.dist x) Finset.univ_nonempty
  exact ⟨y,le_antisymm (treeDist_le _ _ _) (Finset.sup_le hy)⟩

theorem treeD_attain (ht : G.IsTree) : ∃ x y, G.dist x y = treeD G := by
  have : Nonempty V := ht.connected.nonempty
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ (treeE G) Finset.univ_nonempty
  obtain ⟨y,hy⟩ := treeE_attain G x
  exact ⟨x,y,hy.trans (le_antisymm (treeE_le _ _) (Finset.sup_le hx))⟩

theorem treeE_diam (ht : G.IsTree) (hd : G.dist z w = treeD G) (x : V) :
    treeE G x = max (G.dist x z) (G.dist x w) := by
  obtain ⟨y,hy⟩ := treeE_attain G x
  have := treeFour ht x y z w
  have := treeBound G y w
  have := treeBound G y z
  have := treeDist_le G x z
  have := treeDist_le G x w
  omega

theorem treeE_cross (ht : G.IsTree) (x y : V) :
    G.dist x y + treeD G ≤ treeE G x + treeE G y := by
  obtain ⟨z,w,hd⟩ := treeD_attain ht
  have := treeFour ht x y z w
  have := treeDist_le G x z
  have := treeDist_le G x w
  have := treeDist_le G y z
  have := treeDist_le G y w
  omega

theorem treeE_tri (ht : G.IsTree) (x y : V) : treeE G x ≤ G.dist x y + treeE G y := by
  obtain ⟨t,he⟩ := treeE_attain G x
  rw [← he]
  exact ht.connected.dist_triangle.trans (Nat.add_le_add_left (treeDist_le G y t) _)

theorem treeE_trans (ht : G.IsTree) (x y z : V) :
    G.dist x z + treeE G y ≤
    max (G.dist x y + treeE G z) (G.dist y z + treeE G x) := by
  obtain ⟨w,he⟩ := treeE_attain G y
  have hh := treeFour ht x z y w
  rw [SimpleGraph.dist_comm (u := z) (v := y)] at hh
  have := treeDist_le G z w
  have := treeDist_le G x w
  omega

def treeGood (G : SimpleGraph V) (v : V) : Prop :=
  ∃ x y, x ≠ v ∧ y ≠ v ∧ G.dist x y = treeD G

noncomputable def treeParts (G : SimpleGraph V) : TreePieces V :=
  ⟨G.dist,treeE G,treeD G,fun v => valence G v = 1 ∧ treeGood G v⟩

theorem treeValid (ht : G.IsTree) : (treeParts G).Valid := by
  refine ⟨⟨fun _ => .inl rfl, ?_, ?_⟩, ?_⟩
  · intro x y
    simp only [TreePieces.Rel,treeParts,SimpleGraph.dist_comm (u := y) (v := x),
      Nat.add_comm (treeE G y),eq_comm (a := y),imp_self]
  · intro x y z h₁ h₂
    rcases h₁ with rfl|h₁
    · exact h₂
    rcases h₂ with rfl|h₂
    · exact Or.inr h₁
    right
    simp only [treeParts] at h₁ h₂ ⊢
    have := treeE_trans ht x y z
    omega
  · intro x y h
    exact le_antisymm (treeE_cross ht x y) (le_of_not_gt fun e => h (.inr e))

theorem treeCrossExact (ht : G.IsTree) (h : ¬(treeParts G).Rel x y) :
    G.dist x y + treeD G = treeE G x + treeE G y := (treeValid ht).cross x y h

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y a z : V}

theorem treeE_half (ht : G.IsTree) (x : V) : treeD G ≤ 2 * treeE G x := by
  have h := treeE_cross ht x x
  rw [SimpleGraph.dist_self] at h
  omega

theorem treeE_leaf (ht : G.IsTree) (hd : 5 ≤ treeD G) (hv : valence G x = 1) :
    treeD G < 2 * treeE G x := by
  obtain ⟨y,hy⟩ := treeE_attain G x
  have := treeE_half ht x
  have hne : y ≠ x := by rintro rfl; rw [SimpleGraph.dist_self] at hy; omega
  obtain ⟨u,hu,_⟩ := treeDistance_first ht.connected hne
  obtain ⟨v,he⟩ := treeE_attain G u
  have hh := treeE_half ht u
  have h : v ≠ x := by
    rintro rfl
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hu.symm] at he
    omega
  have h₁ := treeLeafStep ht hv hu h
  have := treeDist_le G x v
  omega

theorem treeE_outward (ht : G.IsTree) (hd : 5 ≤ treeD G) (hv : valence G x ≠ 1) :
    ∃ y, G.Adj x y ∧ treeE G y = treeE G x + 1 := by
  classical
  obtain ⟨t,he⟩ := treeE_attain G x
  have := treeE_half ht x
  have hne : t ≠ x := by rintro rfl; rw [SimpleGraph.dist_self] at he; omega
  obtain ⟨u,hu,hr,_⟩ := treeDistance_first ht.connected hne
  have h : ∃ y, G.Adj x y ∧ u ≠ y := by
    by_contra! hn
    have hm : G.neighborFinset x = {u} := by
      ext i
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun e => (hn i e).symm,fun e => e.symm ▸ hu⟩
    apply hv
    rw [valence_degree,← SimpleGraph.card_neighborFinset_eq_degree,hm,Finset.card_singleton]
  obtain ⟨y,hy,huy⟩ := h
  have hny : ¬(treeCut G x).Reachable y t :=
    fun h => huy (treeCut_unique ht hu hy (hr.trans h.symm))
  have hi := treeDistance_split ht.connected hny
  have hj := treeE_tri ht y x
  have := treeDist_le G y t
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hy.symm] at hi hj
  exact ⟨y,hy,by omega⟩

theorem treeE_leafEnd (ht : G.IsTree) (hd : 5 ≤ treeD G) (hv : valence G x = 1)
    (he : treeE G y = treeE G x + G.dist x y) : y = x := by
  by_contra hne
  obtain ⟨u,hu,_⟩ := treeDistance_first ht.connected hne
  obtain ⟨t,hh⟩ := treeE_attain G y
  by_cases e : t = x
  · subst t
    rw [SimpleGraph.dist_comm] at hh
    have := treeE_half ht x
    omega
  have hi := treeDist_le G x t
  have hj := ht.connected.dist_triangle (u := y) (v := u) (w := t)
  rw [SimpleGraph.dist_comm (u := y) (v := u)] at hj
  rw [treeLeafStep ht hv hu e] at hi
  rw [treeLeafStep ht hv hu hne] at he
  omega

theorem treeE_extend (ht : G.IsTree) (hd : 5 ≤ treeD G) (x : V) :
    ∃ y, valence G y = 1 ∧ treeE G y = treeE G x + G.dist x y := by
  classical
  let S := Finset.univ.filter fun y => treeE G y = treeE G x + G.dist x y
  obtain ⟨y,hy,hm⟩ := Finset.exists_max_image S (treeE G) ⟨x,by simp [S]⟩
  have he := (Finset.mem_filter.mp hy).2
  refine ⟨y,?_,he⟩
  by_contra hf
  obtain ⟨z,hz,hh⟩ := treeE_outward ht hd hf
  have hi := ht.connected.dist_triangle (u := x) (v := y) (w := z)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hz] at hi
  have hj := treeE_tri ht z x
  rw [SimpleGraph.dist_comm] at hj
  have hl := hm z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
  omega

theorem treeE_same (h : treeD G < 2 * treeE G x)
    (he : treeE G y = treeE G x + G.dist x y) : (treeParts G).Rel x y := by
  right
  simp only [treeParts]
  omega

theorem treeE_tip (ht : G.IsTree) (hd : 5 ≤ treeD G) (he : treeE G x = treeD G) :
    valence G x = 1 := by
  by_contra hn
  obtain ⟨y,_,hy⟩ := treeE_outward ht hd hn
  have := treeE_le G y
  omega

theorem treeE_top (h : G.dist x y = treeD G) : treeE G x = treeD G :=
  le_antisymm (treeE_le _ _) (h ▸ treeDist_le G x y)

theorem treeE_opposite (hd : 5 ≤ treeD G) (he : G.dist x y = treeD G) :
    ¬ (treeParts G).Rel x y := by
  rintro (rfl|h)
  · rw [SimpleGraph.dist_self] at he
    omega
  simp only [treeParts] at h
  have := treeE_le G x
  have := treeE_le G y
  omega

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {x y a b z : V}

def treeMandatory (G : SimpleGraph V) : Prop := ∃ a, ¬ treeGood G a

theorem treeBadValue (ht : G.IsTree) (ha : ¬ treeGood G a) :
    treeE G a = treeD G := by
  obtain ⟨x,y,he⟩ := treeD_attain ht
  by_cases hx : x = a
  · exact hx ▸ treeE_top he
  by_cases hy : y = a
  · subst y
    rw [SimpleGraph.dist_comm] at he
    exact treeE_top he
  exact (ha ⟨x,y,hx,hy,he⟩).elim

theorem treeBadUnique (ht : G.IsTree) (hd : 5 ≤ treeD G)
    (ha : ¬treeGood G a) (hr : (treeParts G).Rel a x)
    (he : treeE G x = treeD G) : x = a := by
  obtain ⟨y,hy⟩ := treeE_attain G x
  rw [he] at hy
  by_contra h
  exact ha ⟨x,y,h,fun e => treeE_opposite hd hy (e.symm ▸ (treeValid ht).eqv.symm hr),hy⟩

theorem treeOppositeValue (ht : G.IsTree) (hx : treeE G x = treeD G)
    (hy : treeE G y = treeD G) (h : ¬(treeParts G).Rel x y) :
    G.dist x y = treeD G := by
  have := treeCrossExact ht h
  omega

theorem treeGoodTwin (ht : G.IsTree) (hd : 5 ≤ treeD G)
    (hm : treeMandatory G) (hg : treeGood G a) (he : treeE G a = treeD G) :
    ∃ x, (treeParts G).Rel a x ∧ treeE G x = treeD G ∧ x ≠ a := by
  obtain ⟨b,hb⟩ := hm
  have hg₀ := hg
  obtain ⟨x,y,hx,hy,h⟩ := hg
  have hu := treeE_top h
  rw [SimpleGraph.dist_comm] at h
  have hv := treeE_top h
  by_cases rx : (treeParts G).Rel a x
  · exact ⟨x,rx,hu,hx⟩
  by_cases ry : (treeParts G).Rel a y
  · exact ⟨y,ry,hv,hy⟩
  have hab : a ≠ b := fun e => hb (e ▸ hg₀)
  have xeq : x = b := by
    by_contra e
    exact hb ⟨a,x,hab,e,treeOppositeValue ht he hu rx⟩
  have yeq : y = b := by
    by_contra e
    exact hb ⟨a,y,hab,e,treeOppositeValue ht he hv ry⟩
  apply False.elim
  have := treeE_opposite hd h
  exact this (.inl (yeq.trans xeq.symm))

theorem treeActiveMove (ht : G.IsTree) (hu : H.IsTree) (hd : 5 ≤ treeD G)
    (hd' : treeD G = treeD H) (hm : treeMandatory H → treeMandatory G)
    (p : Equiv.Perm V) (hpart : ∀ z, (treeParts G).Rel x z ↔ (treeParts H).Rel y (p z))
    (he : ∀ z, (treeParts G).Rel x z → treeE G z = treeE H (p z))
    (hf : ∀ u, (treeParts G).Rel x u → ∀ z, (treeParts G).Rel x z →
      G.dist u z = H.dist (p u) (p z))
    (hxa : (treeParts G).Rel x a) (ha : (treeParts G).active a) :
    (treeParts H).active (p a) := by
  have hg := (treeValid ht).eqv
  have hh := (treeValid hu).eqv
  have ht' : 5 ≤ treeD H := by omega
  have hp := (hpart _).mp hxa
  constructor
  · by_contra e
    obtain ⟨z,hz,ez⟩ := treeE_outward hu ht' e
    obtain ⟨w,rfl⟩ := p.surjective z
    rw [← SimpleGraph.dist_eq_one_iff_adj] at hz
    have hr := treeE_leaf ht hd ha.1
    rw [he _ hxa,hd'] at hr
    have hw := (hpart w).mpr (hh.trans hp (treeE_same hr (by omega)))
    rw [← he _ hw,← he _ hxa] at ez
    rw [← hf a hxa w hw] at hz
    have hwa : w = a := treeE_leafEnd ht hd ha.1 (by omega)
    rw [hwa] at ez
    omega
  · by_contra hbad
    have hv := treeBadValue hu hbad
    rw [← he _ hxa,← hd'] at hv
    obtain ⟨z,hr,hz,hne⟩ := treeGoodTwin ht hd (hm ⟨_,hbad⟩) ha.2 hv
    have hxz := hg.trans hxa hr
    have hpz := hh.trans (hh.symm hp) ((hpart z).mp hxz)
    exact hne (p.injective (treeBadUnique hu ht' hbad hpz
      ((he z hxz).symm.trans (hz.trans hd'))))

theorem treeLocalActive (ht : G.IsTree) (hu : H.IsTree) (hd : 5 ≤ treeD G)
    (hd' : treeD G = treeD H) (hm : treeMandatory G ↔ treeMandatory H)
    (x y : V) (p : Equiv.Perm V) (hs : ((treeParts G).part x).map p.toEmbedding =
      (treeParts H).part y)
    (he : ∀ u ∈ (treeParts G).part x, treeE G u = treeE H (p u))
    (hf : ∀ u ∈ (treeParts G).part x, ∀ z ∈ (treeParts G).part x,
      G.dist u z = H.dist (p u) (p z))
    (u : V) (hx : u ∈ (treeParts G).part x) :
    (treeParts G).active u ↔ (treeParts H).active (p u) := by
  have hpart (z : V) : (treeParts G).Rel x z ↔ (treeParts H).Rel y (p z) := by
    rw [← TreePieces.mem_part,← TreePieces.mem_part,← hs]
    exact (Finset.mem_map' _).symm
  simp only [TreePieces.mem_part] at he hf hx
  refine ⟨treeActiveMove ht hu hd hd' hm.mpr p hpart he hf hx,fun h => ?_⟩
  have hr (z : V) : (treeParts H).Rel y z ↔ (treeParts G).Rel x (p.symm z) := by
    simp [hpart]
  have hr' (z) (hz : (treeParts H).Rel y z) : treeE H z = treeE G (p.symm z) := by
    simpa using (he _ ((hr z).mp hz)).symm
  have hf' (a) (ha : (treeParts H).Rel y a) (b) (hb : (treeParts H).Rel y b) :
      H.dist a b = G.dist (p.symm a) (p.symm b) := by
    simpa using (hf _ ((hr a).mp ha) _ ((hr b).mp hb)).symm
  simpa using treeActiveMove hu ht (by omega) hd'.symm hm.mp p.symm hr hr' hf'
    ((hpart u).mp hx) h

end GraphReconstructionDeckAndAlgebraicSystems
