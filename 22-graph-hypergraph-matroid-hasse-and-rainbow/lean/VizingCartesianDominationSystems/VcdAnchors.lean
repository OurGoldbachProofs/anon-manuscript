import VizingCartesianDominationSystems.VcdLayers
import VizingCartesianDominationSystems.VcdSparse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

def Supplies (G : SimpleGraph V) (H : SimpleGraph W) (R : W → Finset V)
    (z : W → V) (M : Finset W) : Prop :=
  ∀ y x, ¬ Near G x (z y) → ¬ Hits G (R y) x →
    ∃ t, Near H y t ∧ t ≠ y ∧ x ∈ R t ∧ (y ∈ M → t ∉ M)

omit [Fintype V] in
theorem anchor_points (hd : Dominates (G.boxProd H) D) (c : V) :
    ∃ M : Finset W, ∃ z : W → V,
      Free H M ∧ M ⊆ missed H (row D c) ∧ Covers H (missed H (row D c)) M ∧
      (∀ y, Near G c (z y)) ∧ (∀ y, y ∉ M → z y = c) ∧
      ∀ y ∈ M, (z y,y) ∈ D := by
  classical
  obtain ⟨M,hs,hf,hc⟩ := maximalFree H (missed H (row D c))
  have h (y : W) : ∃ a, Near G c a ∧ (y ∉ M → a = c) ∧ (y ∈ M → (a,y) ∈ D) := by
    by_cases hy : y ∈ M
    · obtain ⟨⟨a,b⟩,ha,he⟩ := hd (c,y)
      rcases (product_near G H).mp he with ⟨e,rfl⟩ | ⟨e,rfl⟩
      · exact ⟨a,e,fun hn => (hn hy).elim,fun _ => ha⟩
      · exact ((in_missed H).mp (hs hy) ⟨b,in_row.mpr ha,e⟩).elim
    · exact ⟨c,near_self G _,fun _ => rfl,fun he => (hy he).elim⟩
  exact ⟨M,fun y => (h y).choose,hf,hs,hc,fun y => (h y).choose_spec.1,
    fun y => (h y).choose_spec.2.1,fun y => (h y).choose_spec.2.2⟩

noncomputable def residual (D : Finset (V × W)) (z : W → V) (y : W) :=
  select (row (flipSet D) y) (· ≠ z y)

omit [Fintype W] in
theorem survivor {z : W → V} {x : V} {y : W} :
    x ∈ residual D z y ↔ (x,y) ∈ D ∧ x ≠ z y := by
  simp [residual,selected,in_row,flip_mem]

theorem survives (hd : Dominates (G.boxProd H) D) {c : V} {M : Finset W} {z : W → V}
    (hf : Free H M) (hs : M ⊆ missed H (row D c))
    (hn : ∀ y, Near G c (z y)) (hz : ∀ y, y ∉ M → z y = c) :
    Supplies G H (residual D z) z M := by
  intro y x he hx
  obtain ⟨⟨a,b⟩,ha,hu⟩ := hd (x,y)
  rcases (product_near G H).mp hu with ⟨e,rfl⟩|⟨e,rfl⟩
  · exact (hx ⟨a,survivor.mpr ⟨ha,fun ee => he (ee ▸ e)⟩,e⟩).elim
  · have hne : b ≠ y := by
      rintro rfl
      exact hx ⟨x,survivor.mpr ⟨ha,fun ee => he (Or.inl ee)⟩,near_self G _⟩
    have hfree : y ∈ M → b ∉ M := fun hy hb => hne (hf _ hb _ hy (turn H e))
    refine ⟨b,e,hne,survivor.mpr ⟨ha,?_⟩,hfree⟩
    intro eq
    by_cases hy : y ∈ M
    · have eu := eq.trans (hz _ (hfree hy))
      exact (in_missed H).mp (hs hy) ⟨b,in_row.mpr (eu ▸ ha),e⟩
    · exact he (by rw [hz _ hy,eq]; exact turn G (hn _))

end VizingCartesianDominationSystems
