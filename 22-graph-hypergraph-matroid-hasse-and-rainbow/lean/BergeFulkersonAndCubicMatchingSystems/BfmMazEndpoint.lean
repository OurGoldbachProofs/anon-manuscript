import BergeFulkersonAndCubicMatchingSystems.BfmMazGluing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! Endpoints of a two-edge cut. At a shared endpoint, flipping one
vertex of the cut would expose a bridge. -/

variable {V E : Type} {G : Graph V E} {f : V → Bool} {a b : E}

def Inc (G : Graph V E) (e : E) (v : V) : Prop := G.left e = v ∨ G.right e = v

def TwoCut (G : Graph V E) (f : V → Bool) (a b : E) : Prop :=
  a ≠ b ∧ ∀ e, Cross G f e ↔ e = a ∨ e = b

theorem complete_pair (s : E × E × E) (hd : distinct s) (hab : a ≠ b)
    (ha : occurs a s) (hb : occurs b s) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ ∀ k, occurs k s ↔ k = a ∨ k = b ∨ k = c := by
  unfold distinct at hd
  unfold occurs at ha hb ⊢
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  all_goals first | grind | exact ⟨s.1, by grind⟩ | exact ⟨s.2.1, by grind⟩ | exact ⟨s.2.2, by grind⟩

theorem third_edge {v : V} (hab : a ≠ b) (ha : Inc G a v) (hb : Inc G b v) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ ∀ k, Inc G k v ↔ k = a ∨ k = b ∨ k = c := by
  obtain ⟨c,h₁,h₂,h₃⟩ := complete_pair _ (G.distinctAt v) hab
    ((G.incident v a).mpr ha) ((G.incident v b).mpr hb)
  exact ⟨c,h₁,h₂,fun k => (G.incident v k).symm.trans (h₃ k)⟩

theorem flip_cross [DecidableEq V] (G : Graph V E) (f : V → Bool) (v : V) (k : E) :
    Cross G (fun u => if u = v then !f u else f u) k ↔
      ¬ (Cross G f k ↔ Inc G k v) := by
  have h := G.proper k
  unfold Cross Inc
  by_cases hl : G.left k = v <;> by_cases hr : G.right k = v <;>
    cases h₁ : f (G.left k) <;> cases h₂ : f (G.right k) <;> grind

theorem no_single (hb : Bridgeless G) (f : V → Bool) (e : E)
    (h : ∀ k, Cross G f k ↔ k = e) : False := by
  apply (h e).mpr rfl
  exact hb e f (fun k hk => not_not.mp (fun hn => hk ((h k).mp hn)))

theorem TwoCut.separate (hc : TwoCut G f a b) (hb : Bridgeless G) (v : V)
    (ha : Inc G a v) (hb' : Inc G b v) : False := by
  classical
  obtain ⟨c,hca,hcb,hc'⟩ := third_edge hc.1 ha hb'
  apply no_single hb (fun u => if u = v then !f u else f u) c
  intro k
  rw [flip_cross, hc.2 k, hc' k]
  grind

theorem Cross.endpoint (h : Cross G f a) (t : Bool) : ∃ v, f v = t ∧ Inc G a v := by
  by_cases hl : f (G.left a) = t
  · exact ⟨G.left a, hl, Or.inl rfl⟩
  · unfold Cross at h
    exact ⟨G.right a, by cases t <;> grind, Or.inr rfl⟩

theorem Cross.unique (h : Cross G f a) {v w : V}
    (he : f v = f w) (hv : Inc G a v) (hw : Inc G a w) : v = w := by
  unfold Cross at h
  unfold Inc at hv hw
  grind

theorem Cross.collapse (h : Cross G f a) {t : Bool} (r : {v // f v = t})
    (v : {v // f v = t}) (hv : Inc G a v.val) :
    (Bfm.Maz.collapse f t r (G.left a) = v ∧ Bfm.Maz.collapse f t r (G.right a) = r) ∨
    (Bfm.Maz.collapse f t r (G.left a) = r ∧ Bfm.Maz.collapse f t r (G.right a) = v) := by
  unfold Cross at h
  have hs := v.property
  unfold Bfm.Maz.collapse
  rcases hv with hl | hr
  · have hn : f (G.right a) ≠ t := fun hr => h (((congrArg f hl).trans hs).trans hr.symm)
    left
    simp [hl, hn, hs]
  · have hn : f (G.left a) ≠ t := fun hl => h (hl.trans ((congrArg f hr).trans hs).symm)
    right
    simp [hr, hn, hs]

end Bfm.Maz
