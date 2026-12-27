import ListEdgeColoringPfaffianAndBurnsideSystems.LecBurnside
import ListEdgeColoringPfaffianAndBurnsideSystems.LecFixed
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Rounds

variable {V W H : Type} [Group H]

@[instance_reducible] def action (r : H →* Equiv.Perm V) : MulAction H (Rounds V) where
  smul g c := rename (r g) c
  one_smul c := by change rename (r 1) c = c; rw [map_one]; rfl
  mul_smul g k c := by change rename (r (g * k)) c = _; rw [map_mul]; rfl

def leftPart (V W : Type) : Equiv.Perm V →* Equiv.Perm (V ⊕ W) :=
  (Equiv.Perm.sumCongrHom V W).comp (MonoidHom.inl _ _)

@[simp] theorem left_inl (e : Equiv.Perm V) (x : V) :
    leftPart V W e (.inl x) = .inl (e x) := rfl

@[simp] theorem left_inr (e : Equiv.Perm V) (x : W) :
    leftPart V W e (.inr x) = .inr x := rfl

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem left_support (e : Equiv.Perm V) :
    (leftPart V W e).support.card = e.support.card := by
  have eq : (leftPart V W e).support =
      e.support.map (Function.Embedding.inl : V ↪ V ⊕ W) := by
    ext x
    cases x <;> simp [Equiv.Perm.mem_support]
  rw [eq, Finset.card_map]

theorem action_dvd [Fintype H] (r : H →* Equiv.Perm V)
    (hf : ∀ g c, rename (r g) c = c → g = 1) :
    (Fintype.card H : ℤ) ∣ signed V := by
  classical
  let _ := action r
  exact Burnside.free_dvd weight (fun g c => weight_rename (r g) c) hf

theorem odd_block [Fintype H] [Nonempty W] (r : H →* Equiv.Perm V)
    (hodd : Odd (Fintype.card V)) (hr : ∀ g, g ≠ 1 → ∀ i, r g i ≠ i) :
    (Fintype.card H : ℤ) ∣ signed (V ⊕ W) := by
  apply action_dvd ((leftPart V W).comp r)
  intro g c hc
  by_contra hn
  obtain ⟨w⟩ := ‹Nonempty W›
  have ev := even_support hc (left_inr (r g) w)
  have eq : (r g).support = Finset.univ := by
    ext i
    simp [Equiv.Perm.mem_support, hr g hn]
  rw [MonoidHom.comp_apply, left_support, eq, Finset.card_univ] at ev
  exact (Nat.not_even_iff_odd.mpr hodd) ev

end Rounds

end Lec
