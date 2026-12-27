import BergeFulkersonAndCubicMatchingSystems.BfmMazSquare

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! Delete the two side edges b and d. Contract each exterior edge
onto the exterior endpoint. The two surviving square edges replace
the pairs of exterior edges at all remaining vertices. -/

variable {V E : Type} {G : Graph V E} {S : Square G}

theorem Link.touch {x y : V} {e : E} {X : Type} (h : Link G x e y) (q : V → X) (v : X) :
    Touch G q v e ↔ q x ≠ q y ∧ (q x = v ∨ q y = v) := by
  have he := h.ends
  unfold Touch Survives
  grind

section

variable [DecidableEq V]

instance outDecidable (S : Square G) : DecidablePred S.Out :=
  fun v => by unfold Square.Out; infer_instance

def Wings.shrink (W : Wings S) (x : V) : {v // S.Out v} :=
  if h : S.Out x then ⟨x,h⟩ else
  if x = S.u then W.p else if x = S.v then W.q else if x = S.w then W.r else W.s

theorem Wings.fixed (W : Wings S) (x : {v // S.Out v}) :
    W.shrink x.val = x := by
  simp [shrink,x.property]

theorem Wings.corners (W : Wings S) :
    W.shrink S.u = W.p ∧ W.shrink S.v = W.q ∧
    W.shrink S.w = W.r ∧ W.shrink S.z = W.s := by
  simp [shrink, Square.Out, S.ha.ne.symm,S.uw.symm,S.hb.ne.symm,S.hd.ne,S.vz.symm,S.hc.ne.symm]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Wings.touch_a (W : Wings S) (x : {v // S.Out v}) :
    Touch G W.shrink x S.a ↔ Inc G W.A x.val ∨ Inc G W.B x.val := by
  obtain ⟨h₁,h₂,_,_⟩ := W.only x.property
  rw [S.ha.touch, W.corners.1, W.corners.2.1, and_iff_right W.pq,h₁,h₂,
    Subtype.val_inj,Subtype.val_inj]
  grind

theorem Wings.touch_c (W : Wings S) (x : {v // S.Out v}) :
    Touch G W.shrink x S.c ↔ Inc G W.C x.val ∨ Inc G W.D x.val := by
  obtain ⟨_,_,h₁,h₂⟩ := W.only x.property
  rw [S.hc.touch, W.corners.2.2.1, W.corners.2.2.2, and_iff_right W.rs,h₁,h₂,
    Subtype.val_inj,Subtype.val_inj]
  grind

theorem Wings.no_wings (W : Wings S) (x : {v // S.Out v}) (k : E)
    (h : Touch G W.shrink x k) : k ≠ W.A ∧ k ≠ W.B ∧ k ≠ W.C ∧ k ≠ W.D := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := W.corners
  have ha := W.hA.touch W.shrink x
  have hb := W.hB.touch W.shrink x
  have hc := W.hC.touch W.shrink x
  have hd := W.hD.touch W.shrink x
  rw [h₁,W.fixed] at ha
  rw [h₂,W.fixed] at hb
  rw [h₃,W.fixed] at hc
  rw [h₄,W.fixed] at hd
  grind

theorem Wings.exterior_touch (W : Wings S) (x : {v // S.Out v}) (k : E)
    (hl : S.Out (G.left k)) (hr : S.Out (G.right k)) :
    Touch G W.shrink x k ↔ Inc G k x.val := by
  unfold Touch Survives Inc
  rw [show W.shrink (G.left k) = ⟨G.left k,hl⟩ from W.fixed ⟨G.left k,hl⟩,
    show W.shrink (G.right k) = ⟨G.right k,hr⟩ from W.fixed ⟨G.right k,hr⟩]
  simp only [ne_eq, ← Subtype.val_inj,G.proper,not_false_eq_true,true_and]

end

variable [DecidableEq E]

def Wings.rename (W : Wings S) (k : E) : E :=
  if k = W.A ∨ k = W.B then S.a else if k = W.C ∨ k = W.D then S.c else k

theorem Wings.rename_values (W : Wings S) :
    W.rename W.A = S.a ∧ W.rename W.B = S.a ∧ W.rename W.C = S.c ∧ W.rename W.D = S.c := by
  have hd := W.distinct
  unfold rename
  grind

theorem Wings.inj_here (W : Wings S) (x : {v // S.Out v}) (i j : E)
    (hi : Inc G i x.val) (hj : Inc G j x.val) (he : W.rename i = W.rename j) :
    i = j := by
  have ho := W.only x.property
  have hp := W.pq
  have hr := W.rs
  have hn := S.no_inner x.property hi
  have hm := S.no_inner x.property hj
  have hd := S.inner_distinct
  have hp' : W.p.val ≠ W.q.val := fun he => hp (Subtype.ext he)
  have hr' : W.r.val ≠ W.s.val := fun he => hr (Subtype.ext he)
  unfold rename at he
  grind

theorem Wings.new_distinct (W : Wings S) (x : {v // S.Out v}) :
    Bfm.Maz.distinct (mapStar W.rename (G.star x.val)) := by
  have ha := (G.incident x.val _).mp (Or.inl rfl)
  have hb := (G.incident x.val _).mp (Or.inr (Or.inl rfl))
  have hc := (G.incident x.val _).mp (Or.inr (Or.inr rfl))
  have hd := G.distinctAt x.val
  exact ⟨fun he => hd.1 (W.inj_here x _ _ ha hb he),
    fun he => hd.2.1 (W.inj_here x _ _ ha hc he),fun he => hd.2.2 (W.inj_here x _ _ hb hc he)⟩

end Bfm.Maz
