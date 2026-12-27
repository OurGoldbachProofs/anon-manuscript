import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Circulant

variable {p : ℕ} [Fact p.Prime]

abbrev NZ (p : ℕ) := {a : ZMod p // a ≠ 0}

omit [Fact p.Prime] in
theorem succ_lt (i : Fin (p - 1)) : i.val + 1 < p := by omega

def point (i : Fin (p - 1)) : NZ p :=
  ⟨↑(i.val + 1 : ℕ), by
    intro h
    have hv := ZMod.val_cast_of_lt (succ_lt i)
    rw [h, ZMod.val_zero] at hv
    omega⟩

theorem point_val (i : Fin (p - 1)) : (point i).val.val = i.val + 1 :=
  ZMod.val_cast_of_lt (succ_lt i)

theorem point_bijective : Function.Bijective (point (p := p)) := by
  constructor
  · intro i j h
    have he := congrArg (fun u : NZ p => u.val.val) h
    change (point i).val.val = (point j).val.val at he
    rw [point_val,point_val] at he
    exact Fin.ext (Nat.succ.inj he)
  intro x
  have hn : x.val.val ≠ 0 := fun h => x.property (ZMod.val_injective p (h.trans ZMod.val_zero.symm))
  have hl := ZMod.val_lt x.val
  refine ⟨⟨x.val.val - 1,by omega⟩,Subtype.ext (ZMod.val_injective p ?_)⟩
  rw [point_val]
  exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)

def arrange (p : ℕ) [Fact p.Prime] : Fin (p - 1) ≃ NZ p :=
  Equiv.ofBijective point point_bijective

variable (R : Type) [CommRing R] [CharP R p]

def ι (p : ℕ) [CharP R p] : ZMod p →+* R := ZMod.castHom (dvd_refl p) R

theorem cast_val (x : ZMod p) : ι R p x = (x.val : R) := by
  rw [← map_natCast (ι R p), ZMod.natCast_zmod_val]

def node (p : ℕ) [Fact p.Prime] [CharP R p] (i : Fin (p-1)) : R :=
  ι R p (point i).val

theorem node_value (i : Fin (p - 1)) : node R p i = ↑(i.val + 1 : ℕ) := by
  rw [node, cast_val, point_val]

theorem node_ne (i : Fin (p-1)) : node R p i ≠ 0 := by
  intro h
  exact (point i).property (ZMod.castHom_injective R (h.trans (map_zero (ι R p)).symm))

theorem node_inj : Function.Injective (node R p) := by
  intro i j h
  exact point_bijective.1 (Subtype.ext (ZMod.castHom_injective R h))

omit [CharP R p] in
theorem sum_punctured (f : ZMod p → R) (h : f 0 = 0) :
    (∑ i : Fin (p - 1), f (point i).val) = ∑ a : ZMod p, f a := by
  rw [show (∑ i : Fin (p - 1), f (point i).val) = ∑ i : NZ p, f i.val from
    Equiv.sum_comp (arrange p) (fun i => f i.val), ← Finset.sum_subtype
      (Finset.univ.erase (0 : ZMod p)) (fun _ => by simp) f]
  have hs := Finset.sum_erase_add Finset.univ f (Finset.mem_univ 0)
  rwa [h, add_zero] at hs

end Lec.Circulant

