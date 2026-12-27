import BergeFulkersonAndCubicMatchingSystems.BfmMazSimple

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! Unordered incidences for small circuit reductions. -/

variable {V E : Type} {G : Graph V E} {a b c : E} {u v w : V}

structure Link (G : Graph V E) (u : V) (e : E) (v : V) : Prop where
  ne : u ≠ v
  first : Inc G e u
  last : Inc G e v

theorem Link.rev (h : Link G u a v) : Link G v a u :=
  ⟨h.ne.symm,h.last,h.first⟩

theorem Link.ends (h : Link G u a v) :
    (G.left a = u ∧ G.right a = v) ∨ (G.left a = v ∧ G.right a = u) := by
  rcases h with ⟨hn,hl,hr⟩
  unfold Inc at hl hr
  grind

theorem Link.inc (h : Link G u a v) (w : V) : Inc G a w ↔ w = u ∨ w = v := by
  have he := h.ends
  unfold Inc
  grind

theorem Link.unique (hs : Simple G) (ha : Link G u a v) (hb : Link G u b v) : a = b := by
  have h₁ := ha.ends
  have h₂ := hb.ends
  apply hs
  grind

theorem Link.apart (ha : Link G u a v) (hb : Link G u b w) (hne : v ≠ w) : a ≠ b := by
  rintro rfl
  exact ((ha.inc w).mp hb.last).elim hb.ne.symm hne.symm

theorem Link.cross (ha : Link G u a v) (f : V → Bool) : Cross G f a ↔ f u ≠ f v := by
  have h := ha.ends
  unfold Cross
  grind

theorem Inc.link (h : Inc G a u) : ∃ v, Link G u a v := by
  rcases h with rfl | rfl
  · exact ⟨G.right a,G.proper a,Or.inl rfl,Or.inr rfl⟩
  · exact ⟨G.left a,(G.proper a).symm,Or.inr rfl,Or.inl rfl⟩

def AtVertex (G : Graph V E) (u : V) (a b c : E) : Prop :=
  ∀ k, Inc G k u ↔ k = a ∨ k = b ∨ k = c

theorem AtVertex.degree (hv : AtVertex G u a b c) (x : E → ℕ) :
    Bfm.Maz.degree x (G.star u) = x a + x b + x c := by
  have ha := (G.incident u a).mpr ((hv a).mpr (Or.inl rfl))
  have hb := (G.incident u b).mpr ((hv b).mpr (Or.inr (Or.inl rfl)))
  have hc := (G.incident u c).mpr ((hv c).mpr (Or.inr (Or.inr rfl)))
  have h₁ := (hv _).mp ((G.incident u _).mp (Or.inl rfl))
  have h₂ := (hv _).mp ((G.incident u _).mp (Or.inr (Or.inl rfl)))
  have h₃ := (hv _).mp ((G.incident u _).mp (Or.inr (Or.inr rfl)))
  have hd := G.distinctAt u
  unfold distinct at hd
  unfold occurs at ha hb hc
  unfold Bfm.Maz.degree
  grind

theorem Link.wing (hs : Simple G) (ha : Link G u a v) (hb : Link G u b w)
    (hne : v ≠ w) :
    ∃ x d, Link G u d x ∧ x ≠ v ∧ x ≠ w ∧ AtVertex G u a b d := by
  obtain ⟨d,hda,hdb,hd⟩ := third_edge (ha.apart hb hne) ha.first hb.first
  have hi : Inc G d u := (hd d).mpr (Or.inr (Or.inr rfl))
  obtain ⟨x,hx⟩ := hi.link
  exact ⟨x,d,hx,fun h => hda (Link.unique hs (h ▸ hx) ha),
    fun h => hdb (Link.unique hs (h ▸ hx) hb),hd⟩

theorem cross_iff_some (G : Graph V E) (f : V → Bool) (k : E) :
    Cross G f k ↔ ∃ x y, Link G x k y ∧ f x = true ∧ f y = false := by
  constructor
  · intro h
    unfold Cross at h
    by_cases hl : f (G.left k) = true
    · exact ⟨_,_,⟨G.proper k,Or.inl rfl,Or.inr rfl⟩,hl,by grind⟩
    · exact ⟨_,_,⟨(G.proper k).symm,Or.inr rfl,Or.inl rfl⟩,by grind,by grind⟩
  · rintro ⟨x,y,h,hl,hr⟩
    exact (h.cross f).mpr (by rw [hl,hr]; decide)

end Bfm.Maz
