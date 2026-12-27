import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveShafarevich.FramedPeriods

/-! Fixed parts and a geometric isomorphism torsor. The two nonzero
Hodge degrees of a morphism of weight-one structures are excluded by
the action exchanging the two eigenspaces. -/

variable {U V : Type*} [AddCommGroup U] [AddCommGroup V]

def DeligneFixedPart (invariant degreeZero up down : (U →+ V) → Prop) : Prop :=
  ∀ f, invariant f → ∃ a b c, f = a + b + c ∧ degreeZero a ∧
    invariant b ∧ up b ∧ invariant c ∧ down c

def DenseSpin (flip : U → U) (invariant : (U →+ V) → Prop) : Prop :=
  ∀ f, invariant f → ∀ u, f u = 0 → f (flip u) = 0

def HodgeDecomposition (positive negative : U → Prop) : Prop :=
  ∀ x, ∃ u v, positive u ∧ negative v ∧ x = u + v

theorem no_shift {positive negative : U → Prop} {flip : U → U}
    (decomp : HodgeDecomposition positive negative)
    (swap : ∀ v, negative v → ∃ u, positive u ∧ flip u = v)
    (f : U →+ V) (kill : ∀ u, positive u → f u = 0)
    (stable : ∀ u, f u = 0 → f (flip u) = 0) : f = 0 := by
  ext x
  obtain ⟨u,v,hu,hv,rfl⟩ := decomp x
  obtain ⟨w,hw,rfl⟩ := swap v hv
  exact (map_add f u (flip w)).trans (by rw [kill u hu,stable w (kill w hw),zero_add]; rfl)

theorem recognize {invariant degreeZero up down : (U →+ V) → Prop}
    {positive negative : U → Prop} {flip : U → U}
    (fixedPart : DeligneFixedPart invariant degreeZero up down)
    (density : DenseSpin flip invariant)
    (decomp : HodgeDecomposition positive negative)
    (pn : ∀ v, negative v → ∃ u, positive u ∧ flip u = v)
    (np : ∀ u, positive u → ∃ v, negative v ∧ flip v = u)
    (pos : ∀ f, up f → ∀ u, positive u → f u = 0)
    (neg : ∀ f, down f → ∀ u, negative u → f u = 0)
    {f : U →+ V} (hf : invariant f) : degreeZero f := by
  obtain ⟨a,b,c,rfl,ha,hb,hp,hc,hn⟩ := fixedPart f hf
  have rev : HodgeDecomposition negative positive := by
    intro x
    obtain ⟨u,v,hu,hv,rfl⟩ := decomp x
    exact ⟨v,u,hv,hu,add_comm _ _⟩
  rw [no_shift decomp pn b (pos b hp) (density b hb),
      no_shift rev np c (neg c hn) (density c hc), add_zero, add_zero]
  exact ha

variable {G X E : Type*}

def CohomologicalFaithfulness (realize : X → E) : Prop :=
  Function.Injective realize

def InertiaComparison (act : G → X → X) (realize : X → E)
    (inertia : Set G) : Prop :=
  ∀ g ∈ inertia, ∀ x, realize (act g x) = realize x

theorem fixing_isomorphisms {act : G → X → X} {realize : X → E} {inertia : Set G}
    (torelli : CohomologicalFaithfulness realize)
    (comparison : InertiaComparison act realize inertia) :
    ∀ g ∈ inertia, ∀ x, act g x = x :=
  fun g hg x => torelli (comparison g hg x)

theorem orbit_bound [Fintype X] (s : Finset X) : s.card ≤ Fintype.card X :=
  Finset.card_le_univ _

end EffectiveShafarevich.FramedPeriods

#print axioms EffectiveShafarevich.FramedPeriods.no_shift
#print axioms EffectiveShafarevich.FramedPeriods.recognize
#print axioms EffectiveShafarevich.FramedPeriods.fixing_isomorphisms
#print axioms EffectiveShafarevich.FramedPeriods.orbit_bound
