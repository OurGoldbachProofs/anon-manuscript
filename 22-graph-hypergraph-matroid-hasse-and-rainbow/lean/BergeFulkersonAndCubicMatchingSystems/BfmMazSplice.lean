import BergeFulkersonAndCubicMatchingSystems.BfmMazShrink

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! Validate every star after smoothing the four external edges and
obtain unrestricted double-cover rows on the exterior. -/

variable {V E : Type} {G : Graph V E} {S : Square G}

section

variable [DecidableEq V] [DecidableEq E]

theorem Wings.outgoing (W : Wings S) (x : {v // S.Out v}) (k : E)
    (hk : Inc G k x.val) : Touch G W.shrink x (W.rename k) ∧
      W.rename k ≠ S.b ∧ W.rename k ≠ S.d := by
  have hn := S.no_inner x.property hk
  have h₁ := (W.touch_a x).mpr
  have h₂ := (W.touch_c x).mpr
  obtain ⟨hab,_,had,hbc,_,hcd⟩ := S.inner_distinct
  by_cases ha : k = W.A ∨ k = W.B
  · rw [Wings.rename, ite_eq_left ha]
    exact ⟨h₁ (by grind),hab,had⟩
  by_cases hc : k = W.C ∨ k = W.D
  · rw [Wings.rename, ite_eq_right ha, ite_eq_left hc]
    exact ⟨h₂ (by grind),hbc.symm,hcd⟩
  obtain ⟨hl,hr⟩ := W.exterior hn (by grind)
  rw [Wings.rename, ite_eq_right ha, ite_eq_right hc]
  exact ⟨(W.exterior_touch x k hl hr).mpr hk,hn.2.1,hn.2.2.2⟩

theorem Wings.incoming (W : Wings S) (x : {v // S.Out v}) (k : E)
    (hk : Touch G W.shrink x k) (hb : k ≠ S.b) (hd : k ≠ S.d) :
    ∃ e, Inc G e x.val ∧ k = W.rename e := by
  obtain ⟨ha',hb',hc',hd'⟩ := W.rename_values
  by_cases ha : k = S.a
  · subst k
    rcases (W.touch_a x).mp hk with hi | hi
    · exact ⟨W.A,hi,ha'.symm⟩
    · exact ⟨W.B,hi,hb'.symm⟩
  by_cases hc : k = S.c
  · subst k
    rcases (W.touch_c x).mp hk with hi | hi
    · exact ⟨W.C,hi,hc'.symm⟩
    · exact ⟨W.D,hi,hd'.symm⟩
  have hn := W.no_wings x k hk
  obtain ⟨hl,hr⟩ := W.exterior ⟨ha,hb,hc,hd⟩ hn
  exact ⟨k,(W.exterior_touch x k hl hr).mp hk,by unfold rename; grind⟩

theorem Wings.splice (W : Wings S) :
    Splice G W.shrink S.b S.d (fun x => mapStar W.rename (G.star x.val)) := by
  refine ⟨W.new_distinct, ?_⟩
  intro x k
  rw [mapStar_occurs]
  constructor
  · rintro ⟨e,he,rfl⟩
    exact W.outgoing x e ((G.incident x.val e).mp he)
  · rintro ⟨hk,hb,hd⟩
    obtain ⟨e,hi,he⟩ := W.incoming x k hk hb hd
    exact ⟨e,(G.incident x.val e).mpr hi,he⟩

end

theorem Minimal.outside_rows [Fintype V] [Finite E] (h : Minimal G) (W : Wings S) :
    ∃ m, Double m ∧ (∀ i x, S.Out x → degree (m i) (G.star x) = 1) ∧
      (∀ i, m i W.A = m i W.B) ∧ (∀ i, m i W.C = m i W.D) := by
  classical
  have hs : Fintype.card {v // S.Out v} < Fintype.card V :=
    Fintype.card_subtype_lt (p := S.Out) (x := S.u) (fun he => he.1 rfl)
  obtain ⟨m,dm,hm⟩ := h.splice S.independent W.splice hs
  refine ⟨fun i e => m i (W.rename e),fun e => dm _,fun i x hx => hm i ⟨x,hx⟩,?_,?_⟩
  · intro i
    simp only [W.rename_values.1,W.rename_values.2.1]
  · intro i
    simp only [W.rename_values.2.2.1,W.rename_values.2.2.2]

end Bfm.Maz
