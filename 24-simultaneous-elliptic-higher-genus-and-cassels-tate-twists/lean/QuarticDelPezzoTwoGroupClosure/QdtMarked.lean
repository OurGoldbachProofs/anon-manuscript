module
public import QuarticDelPezzoTwoGroupClosure.QdtLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdt

variable {H : Type} [Group H]

/-- Restriction of a cocycle to one root stabilizer and its own coordinate. -/
theorem marked_character (a b : H → Bit)
    (ha : ∀ x y, a (x*y) = a x + a y)
    (hb : ∀ x y, b (x*y) = b x + b y)
    (test : ∀ x, a x = 0 → b x = 0) :
    b = 0 ∨ b = a := by
  by_cases yes : ∃ x, b x = 1
  · obtain ⟨x,hx⟩ := yes
    have e : a x = 1 := (digit _).resolve_left (fun h => one_ne_zero (hx.symm.trans (test x h)))
    right
    funext y
    rcases digit (a y) with h|h
    · exact (test y h).trans h.symm
    have h' := test (x*y) (by rw [ha,e,h]; decide)
    rw [hb,hx] at h'
    rcases digit (b y) with f | f
    · rw [f,add_zero] at h'
      exact False.elim (one_ne_zero h')
    exact f.trans h.symm
  exact Or.inl (funext fun x => (digit _).resolve_right (fun h => yes ⟨x,h⟩))

variable {V : Type} [AddCommGroup V] [Module Bit V]

theorem ray_test (W : Submodule Bit V) (v : V) :
    v ∈ W ↔ ∀ l : V →ₗ[Bit] Bit, W ≤ l.ker → l v = 0 := by
  constructor
  · exact fun h l hl => hl h
  · intro h
    by_contra no
    have ne : W.mkQ v ≠ 0 := fun z => no (by rw [← Submodule.ker_mkQ W]; exact z)
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one Bit ne
    apply (one_ne_zero : (1 : Bit) ≠ 0)
    refine hl.symm.trans (h (l.comp W.mkQ) ?_)
    intro v hv
    have : W.mkQ v = 0 := LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])
    simp [this]

theorem local_graph {U : Type} [AddCommGroup U] [Module Bit U]
    (ram : Submodule Bit V) (inertia : V →ₗ[Bit] U) (kappa : U →ₗ[Bit] V)
    (hr : kappa.range ≤ ram) (hi : Function.LeftInverse inertia kappa)
    (ht : Disjoint inertia.ker ram) : kappa.range = ram := by
  apply le_antisymm hr
  intro v hv
  have h : v - kappa (inertia v) = 0 := by
    apply (Submodule.disjoint_def.mp ht)
    · simp [hi (inertia v)]
    · exact ram.sub_mem hv (hr ⟨_,rfl⟩)
  exact ⟨_, (sub_eq_zero.mp h).symm⟩

end Qdt
