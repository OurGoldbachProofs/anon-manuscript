import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveShafarevich.ParshinCovers

/-! The first cover is étale. A square root rigidified at a third
section defines the second cover with exactly two simple branch points. -/
variable {X C J F M : Type*}

def Torelli (jac : C → J) : Prop := Function.Injective jac

def JacobianReduction (goodCurve : C → Prop) (goodJac : J → Prop) (jac : C → J) : Prop :=
  ∀ c, goodCurve c → goodJac (jac c)

def SerreIndex (induced : C → Set J) (allIso : C → Set J) (neg : J → J) : Prop :=
  ∀ c t, t ∈ allIso c → t ∈ induced c ∨ neg t ∈ induced c

def etaleGenus (g : ℕ) := 1 + 2^(2*g) * (g-1)

def coverGenus (g : ℕ) := 2 * etaleGenus g

def extensionBound (g : ℕ) := (2^(2*g))^(2*g) * 2^(2*etaleGenus g)

def ParshinData (point : X → Prop) (degree : F → ℕ) (allowed : F → Prop)
    (good : F → C → Prop) (source : M → C) (branch : M → X) (bound : ℕ) : Prop :=
  ∀ x, point x → ∃ l f, degree l ≤ bound ∧ allowed l ∧ good l (source f) ∧ branch f = x

def DeFranchis (source : M → C) (maps : C → Finset M) : Prop :=
  ∀ f, f ∈ maps (source f)

theorem two_stages (g : ℕ) (hg : 2 ≤ g) :
    2 * etaleGenus g - 2 = 2^(2*g) * (2*g - 2) ∧
    2 * coverGenus g - 2 = 2 * (2 * etaleGenus g - 2) + 2 ∧
    2 ≤ coverGenus g := by
  have e : 2*g-2 = 2*(g-1) := by omega
  rw [e]
  unfold coverGenus etaleGenus
  have q : 2^(2*g)*(2*(g-1)) = 2*(2^(2*g)*(g-1)) := by ring
  rw [q]
  omega

theorem branch_search [DecidableEq X] [DecidableEq M] [DecidableEq C]
    {point : X → Prop} {degree : F → ℕ} {allowed : F → Prop} {good : F → C → Prop}
    {source : M → C} {branch : M → X} {bound : ℕ}
    {fields : Finset F} {curves : F → Finset C} {maps : C → Finset M}
    (parshin : ParshinData point degree allowed good source branch bound)
    (hm : ∀ l, degree l ≤ bound → allowed l → l ∈ fields)
    (shaf : ∀ l c, good l c → c ∈ curves l)
    (df : DeFranchis source maps) {x : X} (hx : point x) :
    x ∈ ((fields.biUnion curves).biUnion maps).image branch := by
  obtain ⟨l,f,hd,ha,hc,hf⟩ := parshin x hx
  exact Finset.mem_image.mpr ⟨f, Finset.mem_biUnion.mpr
    ⟨source f,Finset.mem_biUnion.mpr ⟨l,hm l hd ha,shaf l _ hc⟩,df f⟩,hf⟩

theorem geometric_unique {jac : C → J} (t : Torelli jac) {a b : C} (h : jac a = jac b) :
    a = b := t h

theorem hyperelliptic_lift {induced allIso : C → Set J} {neg : J → J}
    (sign : SerreIndex induced allIso neg) (c : C)
    (hyper : ∀ t, neg t ∈ induced c → t ∈ induced c) : allIso c ⊆ induced c := by
  intro t ht
  exact (sign c t ht).elim id (hyper t)

theorem genus_two_sample : etaleGenus 2 = 17 ∧ coverGenus 2 = 34 := by decide

end EffectiveShafarevich.ParshinCovers

#print axioms EffectiveShafarevich.ParshinCovers.two_stages
#print axioms EffectiveShafarevich.ParshinCovers.branch_search
#print axioms EffectiveShafarevich.ParshinCovers.geometric_unique
#print axioms EffectiveShafarevich.ParshinCovers.hyperelliptic_lift
#print axioms EffectiveShafarevich.ParshinCovers.genus_two_sample
