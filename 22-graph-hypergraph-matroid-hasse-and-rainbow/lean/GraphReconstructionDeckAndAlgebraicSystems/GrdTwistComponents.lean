import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V E : Type}

-- Quot identifies endpoints and takes the equivalence closure. Its classes
-- are the components of the spanning subgraph, including isolated vertices.
def TwistLink (g : E → V × V) (s : Finset E) (u v : V) : Prop :=
  ∃ e ∈ s, g e = (u, v)

abbrev TwistFlat (g : E → V × V) (s : Finset E) (f : V → Bool) : Prop :=
  ∀ e ∈ s, f (g e).1 = f (g e).2

noncomputable def twistComponents (g : E → V × V) (s : Finset E) : ℕ :=
  Nat.card (Quot (TwistLink g s))

noncomputable def twistRank (g : E → V × V) (s : Finset E) : ℕ :=
  Nat.card V - twistComponents g s

def twistColorEquiv (g : E → V × V) (s : Finset E) :
    {f : V → Bool // TwistFlat g s f} ≃ (Quot (TwistLink g s) → Bool) where
  toFun f := Quot.lift f.val (by
    intro u v h
    obtain ⟨e, he, huv⟩ := h
    have h' := f.property e he
    rw [huv] at h'
    exact h')
  invFun c := ⟨fun x => c (Quot.mk _ x),
    fun e he => congrArg c (Quot.sound ⟨e, he, rfl⟩)⟩
  left_inv _ := rfl
  right_inv c := by
    funext x
    exact Quot.inductionOn x (fun _ => rfl)

theorem twistFlatCount [Finite V] (g : E → V × V) (s : Finset E) :
    Nat.card {f : V → Bool // TwistFlat g s f} = 2 ^ twistComponents g s := by
  rw [Nat.card_congr (twistColorEquiv g s), Nat.card_fun]
  simp [twistComponents, Nat.card_eq_fintype_card]

theorem twistRankOfColors [Finite V] (g h : E → V × V) (s t : Finset E)
    (p : Equiv.Perm (V → Bool))
    (hp : ∀ f, TwistFlat g s f ↔ TwistFlat h t (p f)) :
    twistRank g s = twistRank h t := by
  let e := p.subtypeEquiv hp
  have eq := Nat.card_congr e
  rw [twistFlatCount, twistFlatCount] at eq
  have ec := Nat.pow_right_injective (a := 2) (by decide) eq
  rw [twistRank, twistRank, ec]

end GraphReconstructionDeckAndAlgebraicSystems
