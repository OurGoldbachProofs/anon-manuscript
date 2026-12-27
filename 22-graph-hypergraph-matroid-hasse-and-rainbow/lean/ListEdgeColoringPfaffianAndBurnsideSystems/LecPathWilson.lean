import ListEdgeColoringPfaffianAndBurnsideSystems.LecPrimeDegree
import Mathlib.NumberTheory.Wilson

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Cyclic


variable {p : ℕ} [Fact p.Prime]

theorem half_card (ho : Odd p) :
    Fintype.card (Half p) = (p - 1) / 2 := by
  have h := Path.card_layers (order ho)
  omega

theorem rep_interval (x : Half p) :
    x.val.val ∈ Finset.Ico 1 ((p - 1) / 2 + 1) := by
  have hi := x.property
  have : NeZero x.val := ⟨half_ne x⟩
  rw [ZMod.val_neg_of_ne_zero] at hi
  have hn : x.val.val ≠ 0 := fun h =>
    half_ne x (ZMod.val_injective p (h.trans ZMod.val_zero.symm))
  rw [Finset.mem_Ico]
  omega

theorem half_product :
    (∏ x : Half p, x.val) = (((p - 1) / 2).factorial : ZMod p) := by
  rw [← Finset.prod_Ico_id_eq_factorial, Nat.cast_prod]
  refine Finset.prod_bij (fun x _ => x.val.val) (fun x _ => rep_interval x)
    (fun _ _ _ _ h => Subtype.ext (ZMod.val_injective p h)) ?_
    (fun x _ => (ZMod.natCast_zmod_val x.val).symm)
  intro y hy
  rw [Finset.mem_Ico] at hy
  have hv : (y : ZMod p).val = y := ZMod.val_natCast_of_lt (by omega)
  have : NeZero (y : ZMod p) := ⟨fun h => by rw [h, ZMod.val_zero] at hv; omega⟩
  have he : (y : ZMod p).val < (-(y : ZMod p)).val := by
    rw [ZMod.val_neg_of_ne_zero, hv]
    omega
  exact ⟨⟨(y : ZMod p),he⟩,Finset.mem_univ _,hv⟩

theorem half_square (ho : Odd p) :
    ((((p - 1) / 2).factorial : ZMod p) ^ 2) ^ 2 = 1 := by
  have hw := ZMod.factorial_eq_neg_one_pow_mul_half_factorial_sq ho
  rw [ZMod.wilsons_lemma] at hw
  have hs := congrArg (fun z : ZMod p => z ^ 2) hw
  rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul] at hs
  exact hs.symm

end Lec.Cyclic

