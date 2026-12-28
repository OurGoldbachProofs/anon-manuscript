import VizingCartesianDominationSystems.VcdPackBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G J : SimpleGraph V}

omit [Fintype V] in
theorem near_mono (h : G ≤ J) {x y : V} (e : Near G x y) : Near J x y :=
  e.imp id fun a => h a

theorem gamma_anti (h : G ≤ J) : gamma J ≤ gamma G := by
  obtain ⟨D,he,hd⟩ := minimumSet G
  rw [← he]
  apply gamma_le
  intro x
  obtain ⟨y,hy,hx⟩ := hd x
  exact ⟨y,hy,near_mono h hx⟩

omit [Fintype V] [Fintype W] in
theorem box_mono (h : G ≤ J) (H : SimpleGraph W) : G.boxProd H ≤ J.boxProd H := by
  intro x y e
  exact e.imp (fun a => ⟨h a.1,a.2⟩) id

theorem spanning (h : G ≤ J) (he : gamma G ≤ gamma J) {H : SimpleGraph W}
    (hj : Sharp J H) : Sharp G H :=
  (Nat.mul_le_mul_right _ he).trans ((show gamma J * gamma H ≤ _ from hj).trans (gamma_anti (box_mono h H)))

theorem maximal_graph (G : SimpleGraph V) :
    ∃ J, G ≤ J ∧ gamma J = gamma G ∧ ∀ K, J ≤ K → gamma J ≤ gamma K → K ≤ J := by
  let S := {J : SimpleGraph V | G ≤ J ∧ gamma G ≤ gamma J}
  obtain ⟨J,hm⟩ := Set.Finite.exists_maximalFor id S (Set.toFinite S) ⟨G,le_rfl,le_rfl⟩
  obtain ⟨⟨h,hg⟩,hv⟩ := hm
  exact ⟨J,h,le_antisymm (gamma_anti h) hg,fun K hk hi =>
    hv (j := K) ⟨h.trans hk,hg.trans hi⟩ hk⟩

theorem no_single {G : SimpleGraph V} (h : 2 ≤ gamma G) (x : V) :
    ∃ z, ¬ Near G z x := by
  by_contra! hn
  have hg := gamma_le G (D := {x}) (fun z => ⟨x,Finset.mem_singleton_self _,hn z⟩)
  rw [Finset.card_singleton] at hg
  omega

theorem no_pair {G : SimpleGraph V} (h : 3 ≤ gamma G) (x y : V) :
    ∃ z, ¬ Near G z x ∧ ¬ Near G z y := by
  classical
  by_contra! hn
  have hg : Dominates G {x,y} := by
    intro z
    by_cases e : Near G z x
    · exact ⟨x,by simp,e⟩
    · exact ⟨y,by simp,hn z e⟩
  have i := (gamma_le G hg).trans (Finset.card_insert_le _ _)
  rw [Finset.card_singleton] at i
  omega

end VizingCartesianDominationSystems
