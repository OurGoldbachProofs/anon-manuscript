import BergeFulkersonAndCubicMatchingSystems.BfmMazGluing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! A three-edge cut admits two contractions to cubic graphs,
each keeping all three crossing edge names. -/

variable {V E : Type} {G : Graph V E} {f : V → Bool}

def ThreeCut (G : Graph V E) (f : V → Bool) (s : E × E × E) : Prop :=
  distinct s ∧ ∀ e, Cross G f e ↔ occurs e s

def capVertex (f : V → Bool) (t : Bool) (v : V) : Option {v // f v = t} :=
  if h : f v = t then some ⟨v,h⟩ else none

theorem seal_some (t : Bool) (x : V) (v : {v // f v = t}) :
    capVertex f t x = some v ↔ x = v.val := by
  constructor
  · unfold capVertex
    split
    · exact fun h => congrArg Subtype.val (Option.some.inj h)
    · simp
  · rintro rfl
    simp [capVertex, v.property]

theorem seal_none (t : Bool) (x : V) : capVertex f t x = none ↔ f x ≠ t := by
  unfold capVertex
  split <;> simp_all

theorem seal_interior (t : Bool) (v : {v // f v = t}) (e : E) :
    occurs e (G.star v.val) ↔ Touch G (capVertex f t) (some v) e := by
  rw [G.incident, Touch, seal_some, seal_some]
  refine ⟨fun h => ⟨?_,h⟩, And.right⟩
  intro he
  have h₁ := (seal_some t (G.left e) v)
  have h₂ := (seal_some t (G.right e) v)
  rw [he] at h₁
  exact G.proper e (by grind)

theorem seal_boundary (t : Bool) (e : E) :
    Touch G (capVertex f t) none e ↔ Cross G f e := by
  unfold Touch Survives Cross
  rw [seal_none, seal_none]
  have h₁ := @seal_none V f t (G.left e)
  have h₂ := @seal_none V f t (G.right e)
  cases t <;> grind

def sealedStar (G : Graph V E) (f : V → Bool) (s : E × E × E) (t : Bool) :
    Option {v // f v = t} → E × E × E
  | none => s
  | some v => G.star v.val

theorem ThreeCut.cubic {s : E × E × E} (hc : ThreeCut G f s) (t : Bool) :
    CubicMap G (capVertex f t) (sealedStar G f s t) := by
  constructor
  · rintro (_ | v)
    · exact hc.1
    · exact G.distinctAt v.val
  · rintro (_ | v) e
    · exact (hc.2 e).symm.trans (seal_boundary t e).symm
    · exact seal_interior t v e

variable [Fintype V] [Finite E]

theorem Minimal.three_side (h : Minimal G) {s : E × E × E} (hc : ThreeCut G f s)
    (t : Bool) (hs : ∃ u v, f u ≠ t ∧ f v ≠ t ∧ u ≠ v) :
    ∃ m, Double m ∧ OnSide G f t m ∧ ∀ i, degree (m i) s = 1 := by
  obtain ⟨m,dm,hm⟩ := h.quotient (hc.cubic t) (side_smaller f t hs)
  exact ⟨m,dm, fun i v hv => hm i (some ⟨v,hv⟩), fun i => hm i none⟩

/-- Every three-edge cut isolates a vertex. -/
theorem Minimal.no_three (h : Minimal G) {s : E × E × E} (hc : ThreeCut G f s)
    (hs : ∀ t : Bool, ∃ u v, f u ≠ t ∧ f v ≠ t ∧ u ≠ v) : False := by
  obtain ⟨m,dm,hm,hms⟩ := h.three_side hc true (hs true)
  obtain ⟨n,dn,hn,hns⟩ := h.three_side hc false (hs false)
  obtain ⟨σ,hσ⟩ := align_three dm dn hms hns
  apply h.fails
  refine glue dm (double_perm dn σ) hm (hn.permute σ) ?_
  intro e he i
  rcases (hc.2 e).mp he with rfl | rfl | rfl
  · exact hσ i 0
  · exact hσ i 1
  · exact hσ i 2

end Bfm.Maz
