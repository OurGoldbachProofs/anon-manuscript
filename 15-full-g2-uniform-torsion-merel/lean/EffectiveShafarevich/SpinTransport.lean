import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveShafarevich.SpinTransport

/-! The orthogonal level field and the central ambiguity of a spin lift.
The variables I and G denote inertia and the group in the spin representation. -/
variable {I G O F C A : Type*}

def KugaSatake (period : C → O) (spin : C → G) (adj : G → O)
    (norm : G → F) (weight : C → F) [One O] [One F] : Prop :=
  ∀ i, adj (spin i) = period i ∧ norm (spin i) = weight i

def CentralKernel [One G] [One O] [One F] (minus : G) (adj : G → O) (norm : G → F) :
    Prop := ∀ g, adj g = 1 → norm g = 1 → g = 1 ∨ g = minus

def SmoothProperBaseChange [One O] (good : A → Prop) (inertia : A → I → O) : Prop :=
  ∀ a, good a → ∀ i, inertia a i = 1

def NeronOggShafarevich [One G] (rho : A → I → G) (good : A → Prop) : Prop :=
  ∀ a, (∀ i, rho a i = 1) → good a

def SpinLevelCover (good : C → Prop) (field : C → F → Prop)
    (degree : F → ℕ) (unramified : F → Prop) (bound : ℕ) : Prop :=
  ∀ x, good x → ∃ l, field x l ∧ degree l ≤ bound ∧ unramified l

/-- The finite inverse problem is formulated on geometric isomorphism classes. -/
def FinitePeriodFibres (maps : C → A → Prop) (preimages : A → Finset C) : Prop :=
  ∀ c a, maps c a → c ∈ preimages a

theorem no_central_sign [One O] [One F] [One G] {period : I → O}
    {spin : I → G} {adj : G → O} {norm : G → F} {weight : I → F} {minus : G}
    (lift : KugaSatake period spin adj norm weight)
    (central : CentralKernel minus adj norm)
    (unram : ∀ i, period i = 1) (units : ∀ i, weight i = 1)
    (level : ∀ i, spin i ≠ minus) (i : I) : spin i = 1 :=
  (central _ ((lift i).1.trans (unram i)) ((lift i).2.trans (units i))).resolve_right (level i)

theorem good_spin [One O] [One F] [One G] {period : C → I → O}
    {rho : A → I → G} {adj : G → O} {norm : G → F} {weight : I → F} {minus : G}
    {goodK : C → Prop} {goodA : A → Prop} {c : C} {a : A}
    (bc : SmoothProperBaseChange goodK period) (nos : NeronOggShafarevich rho goodA)
    (lift : KugaSatake (period c) (rho a) adj norm weight)
    (central : CentralKernel minus adj norm) (hc : goodK c)
    (units : ∀ i, weight i = 1) (level : ∀ i, rho a i ≠ minus) : goodA a :=
  nos a (no_central_sign lift central (bc c hc) units level)

theorem inverse_list [DecidableEq C] {maps : C → A → Prop} {preimages : A → Finset C}
    (finite : FinitePeriodFibres maps preimages)
    {s : Finset A} {c : C} (found : ∃ a ∈ s, maps c a) :
    c ∈ s.biUnion preimages := by
  obtain ⟨a,ha,hm⟩ := found
  exact Finset.mem_biUnion.mpr ⟨a,ha,finite c a hm⟩

/-- An invariant kernel containing the positive eigenspace contains its translate. -/
theorem conjugate_span {U V : Type*} [AddGroup U] [AddGroup V]
    (f : U →+ V) (flip : U → U) (positive : U → Prop)
    (stable : ∀ u, f u = 0 → f (flip u) = 0)
    (decomp : ∀ x, ∃ u v, positive u ∧ positive v ∧ x = u + flip v)
    (kill : ∀ u, positive u → f u = 0) : f = 0 := by
  ext x
  obtain ⟨u,v,hu,hv,rfl⟩ := decomp x
  rw [map_add, kill u hu, stable v (kill v hv), zero_add]
  rfl

theorem clifford_dimension :
    22 - 1 - 2 = (19 : ℕ) ∧ 2^(21-1) = (2 : ℕ)*524288 ∧ 2^19 = (524288 : ℕ) := by
  decide

end EffectiveShafarevich.SpinTransport

#print axioms EffectiveShafarevich.SpinTransport.no_central_sign
#print axioms EffectiveShafarevich.SpinTransport.good_spin
#print axioms EffectiveShafarevich.SpinTransport.inverse_list
#print axioms EffectiveShafarevich.SpinTransport.conjugate_span
#print axioms EffectiveShafarevich.SpinTransport.clifford_dimension
