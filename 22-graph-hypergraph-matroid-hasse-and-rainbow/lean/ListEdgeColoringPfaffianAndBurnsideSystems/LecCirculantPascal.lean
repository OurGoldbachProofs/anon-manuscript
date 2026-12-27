import ListEdgeColoringPfaffianAndBurnsideSystems.LecCirculantPeriod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Circulant.Power


variable {n : ℕ} [NeZero n]

def nz (n : ℕ) [NeZero n] : Fin (n - 1) ≃ NZ n where
  toFun i := ⟨↑(i.val+1 : ℕ),fun h => by
    have hi := ZMod.val_cast_of_lt (succ_lt i)
    rw [h,ZMod.val_zero] at hi
    omega⟩
  invFun x := ⟨x.val.val - 1,by
    have hn := ZMod.val_lt x.val
    have h₀ : x.val.val ≠ 0 := fun h => x.property (ZMod.val_injective n (h.trans ZMod.val_zero.symm))
    omega⟩
  left_inv i := Fin.ext (by simp only [ZMod.val_cast_of_lt (succ_lt i),Nat.add_sub_cancel])
  right_inv x := Subtype.ext (by
    have h₀ : x.val.val ≠ 0 := fun h => x.property (ZMod.val_injective n (h.trans ZMod.val_zero.symm))
    simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₀)])

theorem nz_val (i : Fin (n - 1)) : (nz n i).val.val = i.val+1 :=
  ZMod.val_cast_of_lt (succ_lt i)

variable {R : Type} [CommRing R]

theorem sum_nz (f : ZMod n → R) (h : f 0 = 0) :
    (∑ i : Fin (n - 1), f (nz n i).val) = ∑ a : ZMod n, f a := by
  rw [Equiv.sum_comp (nz n) (fun i => f i.val), ← Finset.sum_subtype
      (Finset.univ.erase (0 : ZMod n)) (fun _ => by simp) f]
  have hs := Finset.sum_erase_add Finset.univ f (Finset.mem_univ 0)
  rwa [h, add_zero] at hs

def pascal (R : Type) [CommRing R] (t b : ℕ) : Matrix (Fin t) (Fin t) R :=
  Matrix.of fun i j => ↑((i.val+b).choose (j.val+b))

theorem pascal_det (t b : ℕ) : (pascal R t b).det = 1 := by
  have h : (pascal R t b).IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    simp [pascal,Nat.choose_eq_zero_of_lt (Nat.add_lt_add_right hij b)]
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp [pascal]

def minor (w : ZMod n → R) : Matrix (NZ n) (NZ n) R :=
  Matrix.of fun i j => w (j.val-i.val)

end Lec.Circulant.Power

