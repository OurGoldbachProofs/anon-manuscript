import ListEdgeColoringPfaffianAndBurnsideSystems.LecLayers
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Layers

variable {p : ℕ}

abbrev FixedZero (p : ℕ) := {σ : Equiv.Perm (F p) // σ 0 = 0}

/-- The fixed-color permutation, exceptional cross difference, initial moving
color, and the two starters. -/
abbrev Data (p : ℕ) := FixedZero p × F p × F p × Starter p × Starter p

def mix (σ : FixedZero p) (f : Starter p) : Equiv.Perm (V p) :=
  Equiv.Perm.sumCongr f.val σ.val

def exchange (p : ℕ) : Equiv.Perm (V p) :=
  Equiv.swap (Sum.inl 0) (Sum.inr 0)

def reverseLayers (p : ℕ) : Equiv.Perm (V p) :=
  (Equiv.sumComm (F p) (F p)).trans
    (Equiv.Perm.sumCongr (Equiv.refl _) (Equiv.neg _))

def leftRow (σ : FixedZero p) (d t : F p) (f : Starter p) (x : F p) :
    Equiv.Perm (V p) :=
  (((shift (-x) (-(x + d))).trans (mix σ f)).trans (exchange p)).trans
    (shift (x + t) 0)

def rightRow (σ : FixedZero p) (d t : F p) (g : Starter p) (x : F p) :
    Equiv.Perm (V p) :=
  ((((shift (-(x - d)) (-x)).trans (reverseLayers p)).trans (mix σ g)).trans
    (exchange p)).trans (shift (x - d + t) 0)

def dataRow (D : Data p) : V p → Equiv.Perm (V p)
  | Sum.inl x => leftRow D.1 D.2.1 D.2.2.1 D.2.2.2.1 x
  | Sum.inr x => rightRow D.1 D.2.1 D.2.2.1 D.2.2.2.2 x

@[simp] theorem mix_l (σ : FixedZero p) (f : Starter p) (x : F p) :
    mix σ f (.inl x) = .inl (f.val x) := rfl

@[simp] theorem mix_r (σ : FixedZero p) (f : Starter p) (x : F p) :
    mix σ f (.inr x) = .inr (σ.val x) := rfl

@[simp] theorem reverse_l (x : F p) : reverseLayers p (.inl x) = .inr (-x) := rfl

@[simp] theorem reverse_r (x : F p) : reverseLayers p (.inr x) = .inl x := rfl

end Lec.Layers
