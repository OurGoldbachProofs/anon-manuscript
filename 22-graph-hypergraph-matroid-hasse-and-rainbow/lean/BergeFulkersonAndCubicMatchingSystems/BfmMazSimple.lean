import BergeFulkersonAndCubicMatchingSystems.BfmMazThreeCut
import BergeFulkersonAndCubicMatchingSystems.BfmMazTwoCut

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! Parallel edges in a cubic multigraph leave at most two exits.
The case of coincident exits is the two-vertex graph with three
parallel edges. -/

variable {V E : Type} {G : Graph V E} {a b : E} {u v : V}

/-- Choosing two disjoint matchings leaves exactly the third one. -/
theorem disjoint_bf {x y : E → ℕ} (hx : PM G x) (hy : PM G y)
    (hd : ∀ e, x e + y e ≤ 1) : BF G := by
  let z := fun e => 1 - (x e + y e)
  have hz : PM G z := by
    intro w
    have hl := hx w
    have hr := hy w
    have ha := hd (G.star w).1
    have hb := hd (G.star w).2.1
    have hc := hd (G.star w).2.2
    unfold degree at hl hr ⊢
    unfold z
    omega
  refine ⟨![x,y,z,x,y,z], ?_, fun e => ?_⟩
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    · exact hx
    · exact hy
    · exact hz
  · change x e + y e + z e + x e + y e + z e = 2
    have h := hd e
    unfold z
    omega

theorem char_pm (P : E → Prop) [DecidablePred P]
    (h : ∀ v, ∃! e, Inc G e v ∧ P e) : PM G (fun e => if P e then 1 else 0) := by
  intro w
  obtain ⟨e,⟨he,hp⟩,hu⟩ := h w
  have hs := G.distinctAt w
  have ha : ∀ k, occurs k (G.star w) → (P k ↔ k = e) := by
    intro k hk
    exact ⟨fun ht => hu k ⟨(G.incident w k).mp hk,ht⟩, fun ht => ht.symm ▸ hp⟩
  have hh := (G.incident w e).mpr he
  have h₁ := ha _ (Or.inl rfl)
  have h₂ := ha _ (Or.inr (Or.inl rfl))
  have h₃ := ha _ (Or.inr (Or.inr rfl))
  unfold degree
  unfold distinct at hs
  unfold occurs at hh
  grind

theorem pair_dipole (ha : ∀ w, Inc G a w) (hb : ∀ w, Inc G b w) (hne : a ≠ b) :
    BF G := by
  classical
  have hr : ∀ e, (∀ w, Inc G e w) → PM G (fun k => if k = e then 1 else 0) :=
    fun e he => char_pm _ (fun w => ⟨e,⟨he w,rfl⟩,fun _ h => h.2⟩)
  exact disjoint_bf (hr a ha) (hr b hb) (fun e => by grind)

theorem pair_cross [DecidableEq V] (u v : V) (hne : u ≠ v) (k : E) :
    Cross G (fun w => decide (w = u ∨ w = v)) k ↔
      ¬ (Inc G k u ↔ Inc G k v) := by
  have hp := G.proper k
  unfold Inc Cross
  grind

theorem parallel_exits (hne : a ≠ b) (hau : Inc G a u) (hav : Inc G a v)
    (hbu : Inc G b u) (hbv : Inc G b v) :
    ∃ c d, ∀ k, (¬ (Inc G k u ↔ Inc G k v)) ↔ c ≠ d ∧ (k = c ∨ k = d) := by
  obtain ⟨c,hca,hcb,hc⟩ := third_edge hne hau hbu
  obtain ⟨d,hda,hdb,hd⟩ := third_edge hne hav hbv
  refine ⟨c,d,fun k => ?_⟩
  rw [hc,hd]
  grind

variable [Fintype V] [Finite E]

theorem Minimal.parallel (h : Minimal G) (huv : u ≠ v) (hne : a ≠ b)
    (hau : Inc G a u) (hav : Inc G a v) (hbu : Inc G b u) (hbv : Inc G b v) :
    False := by
  classical
  obtain ⟨c,d,hh⟩ := parallel_exits hne hau hav hbu hbv
  let f := fun w => decide (w = u ∨ w = v)
  have hf : ∀ k, Cross G f k ↔ c ≠ d ∧ (k = c ∨ k = d) :=
    fun k => (pair_cross u v huv k).trans (hh k)
  by_cases he : c = d
  · have hc : ∀ k, ¬ Cross G f k := fun k hk => ((hf k).mp hk).1 he
    have hall : ∀ w, w = u ∨ w = v := by
      intro w
      have h' := h.connected hc w u
      simpa [f] using h'
    exact h.fails (pair_dipole (fun w => by rcases hall w with rfl | rfl <;> assumption)
      (fun w => by rcases hall w with rfl | rfl <;> assumption) hne)
  · exact h.no_two (show TwoCut G f c d from
      ⟨he,fun k => by rw [hf, and_iff_right he]⟩)

theorem Minimal.simple (h : Minimal G) : Simple G := by
  intro a b he
  by_contra hn
  have hu : Inc G b (G.left a) := by unfold Inc; grind
  have hv : Inc G b (G.right a) := by unfold Inc; grind
  exact h.parallel (G.proper a) hn (Or.inl rfl) (Or.inr rfl) hu hv

end Bfm.Maz
