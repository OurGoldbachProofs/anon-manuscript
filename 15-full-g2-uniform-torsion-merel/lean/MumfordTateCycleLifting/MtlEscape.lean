module

public import MumfordTateCycleLifting.MtlGluing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace MumfordTateCycleLifting

namespace Escape

abbrev V := ℚ × ℚ

def base : V := (0,1)
def target : V := (1,0)
def u (s : ℕ) : V := (s + 2,1)
def v (s : ℕ) : V := (s + 1,1)
def degree (x : V) : ℚ := x.1 + x.2
def square (x : V) : ℚ := x.1 ^ 2 + x.2 ^ 2

/-- An abstract family with one persistent generator. At any fixed
degree only finitely many fibres have new generators. -/
def atlas : CycleAtlas ℕ ℚ V where
  generic := {base}
  localGen s d := {x | x = base ∨ (s + 3 ≤ d ∧ x = u s) ∨ (s + 2 ≤ d ∧ x = v s)}
  chart _ := Unit
  finiteChart _ := inferInstance
  occurs d _ s x := x = base ∨ (s + 3 ≤ d ∧ x = u s) ∨ (s + 2 ≤ d ∧ x = v s)
  cover _ _ _ h := ⟨(), h⟩
  vertical d _ := Set.Iic d
  finiteVertical d _ := Set.finite_Iic d
  transport := by
    intro d _ s x h hs
    change ¬s ≤ d at hs
    rcases h with h | h | h
    · exact h
    · omega
    · omega

def line : Submodule ℚ V where
  carrier := {x | x.1 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    change x.1 = 0 at hx
    change y.1 = 0 at hy
    change x.1 + y.1 = 0
    rw [hx, hy, zero_add]
  smul_mem' := by
    intro a x hx
    change x.1 = 0 at hx
    change a * x.1 = 0
    rw [hx, mul_zero]

def realization : Realizations ℕ ℚ V where
  cycles := atlas
  tate := ⊤
  hodge := line
  frobeniusFixed _ := ⊤
  specializes _ := le_rfl
  absoluteHodge := le_top
  cycleHodge := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (show base ∈ line from rfl))

theorem fixed_pairing (s : ℕ) :
    u s - v s = target ∧ square target = 1 ∧ degree target = 1 ∧
    degree (u s) = (s : ℚ) + 3 ∧ degree (v s) = (s : ℚ) + 2 := by
  simp [Prod.ext_iff, u, v, target, square, degree]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem all_fibres : FibreTate realization := by
  intro s x _
  let A := Submodule.span ℚ (⋃ d, atlas.localGen s d)
  have hu : u s ∈ A := Submodule.subset_span (Set.mem_iUnion.mpr
    ⟨s + 3, .inr (.inl ⟨le_rfl, rfl⟩)⟩)
  have hv : v s ∈ A := Submodule.subset_span (Set.mem_iUnion.mpr
    ⟨s + 2, .inr (.inr ⟨le_rfl, rfl⟩)⟩)
  have hb : base ∈ A := Submodule.subset_span (Set.mem_iUnion.mpr ⟨0, .inl rfl⟩)
  have ht : target ∈ A := (fixed_pairing s).1 ▸ A.sub_mem hu hv
  have he : x.1 • target + x.2 • base = x := by simp [target, base]
  exact he ▸ A.add_mem (A.smul_mem x.1 ht) (A.smul_mem x.2 hb)

theorem not_hodge : target ∉ realization.hodge := by
  change ¬ (1 : ℚ) = 0
  exact one_ne_zero

theorem not_global : target ∉ Submodule.span ℚ atlas.generic :=
  fun h => not_hodge (realization.cycleHodge h)

theorem unbounded (d s : ℕ) (hs : d < s) : target ∉ Submodule.span ℚ (atlas.localGen s d) := by
  apply mt (show target ∈ Submodule.span ℚ (atlas.localGen s d) →
    target ∈ Submodule.span ℚ atlas.generic from ?_) not_global
  intro hm
  refine Submodule.span_mono (s := atlas.localGen s d) ?_ hm
  intro x hx
  rcases hx with h | h | h
  · exact h
  · omega
  · omega

theorem actual_gap : FibreTate realization ∧ target ∈ realization.tate ∧
    target ∉ realization.hodge ∧ ¬ UniformCycleDegreeBound realization := by
  refine ⟨all_fibres, Submodule.mem_top, not_hodge, ?_⟩
  intro h
  have hc : IsClosed (line : Set V) := isClosed_eq continuous_fst continuous_const
  obtain ⟨d, hd⟩ := h target Submodule.mem_top
  obtain ⟨s, hs, y, hy, hm⟩ := hd _ hc.isOpen_compl not_hodge _ (Set.finite_Iic d)
  have hu : atlas.localGen s d ⊆ atlas.generic := by
    intro z hz
    change ¬ s ≤ d at hs
    rcases hz with h' | h' | h'
    · exact h'
    · omega
    · omega
  exact hy (realization.cycleHodge (Submodule.span_mono hu hm))

/-- Even replacing the global Hodge subspace by the entire Tate space
does not make the chosen generic generators span. -/
def matched : Realizations ℕ ℚ V :=
  { realization with hodge := ⊤, absoluteHodge := le_rfl, cycleHodge := le_top }

theorem comparison_without_cycles : FibreTate matched ∧ matched.hodge = matched.tate ∧
    ¬ matched.tate ≤ Submodule.span ℚ matched.cycles.generic :=
  ⟨all_fibres, rfl, fun h => not_global (h (show target ∈ matched.tate from Submodule.mem_top))⟩

end Escape

end MumfordTateCycleLifting
