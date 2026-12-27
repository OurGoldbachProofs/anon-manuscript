import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveShafarevich.TerminalModelSearch

/-! A stopping rule for marked terminal models after an extension.
Model codes denote equivalence classes with a fixed generic identification.
The finite set of codes is discovered by search, not supplied in advance. -/

variable {X L U W : Type*}

/-- A polarized canonical model is necessary for ordinary good reduction. -/
def NefContraction (good rdp : X → Prop) : Prop :=
  ∀ x, good x → rdp x

/-- Simultaneous resolution, followed by a finite residue extension. -/
def ArtinResolution (rdp : X → Prop) (splitGood : X → L → Prop) : Prop :=
  ∀ x, rdp x → ∃ l, splitGood x l

/-- Choosing one marked model identifies the torsor with the split Weyl group. -/
def WeylTorsor (models : Set U) (code : U → W) : Prop :=
  Set.BijOn code models Set.univ

def TerminalBaseChange (good : X → Prop) (splitGood : X → L → Prop)
    (models : X → L → Set U) (extendsGraph : L → U → Prop) : Prop :=
  ∀ x l, good x → splitGood x l → ∃ u ∈ models x l, extendsGraph l u

/-- Descent over the whole tensor square, including its nonreduced fibre. -/
def FlatDescent (good : X → Prop) (models : X → L → Set U)
    (extendsGraph : L → U → Prop) : Prop :=
  ∀ x l u, u ∈ models x l → extendsGraph l u → good x

theorem has_extension {good rdp : X → Prop} {splitGood : X → L → Prop}
    (contract : NefContraction good rdp) (resolve : ArtinResolution rdp splitGood)
    {x : X} (hx : good x) : ∃ l, splitGood x l :=
  resolve x (contract x hx)

theorem full_torsor [Fintype W] [DecidableEq W] {models : Set U} {code : U → W}
    (torsor : WeylTorsor models code) {s : Finset U}
    (sound : ∀ u ∈ s, u ∈ models) (count : s.card = Fintype.card W) :
    ∀ u, u ∈ models ↔ u ∈ s := by
  have hi : Set.InjOn code (s : Set U) := torsor.2.1.mono (fun u hu => sound u hu)
  have hall : s.image code = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn hi, Finset.card_univ, count]
  intro u
  refine ⟨fun hu => ?_,sound u⟩
  have h : code u ∈ s.image code := by rw [hall]; exact Finset.mem_univ _
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp h
  exact (torsor.2.1 (sound v hv) hu he) ▸ hv

theorem decide_reduction [Fintype W] [DecidableEq W]
    {good : X → Prop} {splitGood : X → L → Prop} {models : X → L → Set U}
    {extendsGraph : L → U → Prop} {x : X} {l : L} {s : Finset U} {code : U → W}
    (base : TerminalBaseChange good splitGood models extendsGraph)
    (descend : FlatDescent good models extendsGraph)
    (split : splitGood x l) (torsor : WeylTorsor (models x l) code)
    (sound : ∀ u ∈ s, u ∈ models x l) (count : s.card = Fintype.card W) :
    good x ↔ ∃ u ∈ s, extendsGraph l u := by
  constructor
  · intro hx
    obtain ⟨u,hu,hg⟩ := base x l hx split
    exact ⟨u,(full_torsor torsor sound count u).mp hu,hg⟩
  · rintro ⟨u,hu,hg⟩
    exact descend x l u (sound u hu) hg

/-- Separatedness and density turn equality on the generic fibre into a cocycle. -/
theorem cocycle_of_restriction {G T S : Type*} [Mul G] [Mul T] [Mul S]
    (restrictMap : T →ₙ* S) (faithful : Function.Injective restrictMap)
    (arrows : G → T) (action : G → T → T)
    (generic : ∀ g k, restrictMap (arrows (g*k)) =
      restrictMap (arrows g) * restrictMap (action g (arrows k))) (g k : G) :
    arrows (g*k) = arrows g * action g (arrows k) := by
  apply faithful
  rw [generic, map_mul]

end EffectiveShafarevich.TerminalModelSearch

#print axioms EffectiveShafarevich.TerminalModelSearch.has_extension
#print axioms EffectiveShafarevich.TerminalModelSearch.full_torsor
#print axioms EffectiveShafarevich.TerminalModelSearch.decide_reduction
#print axioms EffectiveShafarevich.TerminalModelSearch.cocycle_of_restriction
