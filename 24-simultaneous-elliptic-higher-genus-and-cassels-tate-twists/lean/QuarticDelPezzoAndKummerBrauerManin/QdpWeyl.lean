module
public import QuarticDelPezzoAndKummerBrauerManin.QdpMasks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

@[ext] structure Weyl where
  p : Equiv.Perm Slot
  b : Word
  even : ∑ i, b i = 0

def weylEquiv : Weyl ≃ Equiv.Perm Slot × Masks 0 where
  toFun g := (g.p,⟨g.b,g.even⟩)
  invFun v := ⟨v.1,v.2.val,v.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Weyl := Fintype.ofEquiv _ weylEquiv.symm

theorem weyl_order : Fintype.card Weyl = 1920 := by
  rw [Fintype.card_congr weylEquiv,Fintype.card_prod,Fintype.card_perm,mask_count,
    Fintype.card_fin]
  rfl

instance : Group Weyl where
  mul x y := ⟨x.p * y.p, fun i => x.b (y.p i) + y.b i, by
    rw [Finset.sum_add_distrib,Equiv.sum_comp,x.even,y.even,add_zero]⟩
  one := ⟨1,0,by simp⟩
  inv x := ⟨x.p⁻¹, fun i => x.b (x.p.symm i), by rw [Equiv.sum_comp,x.even]⟩
  mul_assoc x y z := Weyl.ext (mul_assoc _ _ _) (funext fun i => add_assoc _ _ _)
  one_mul x := Weyl.ext (one_mul _) (funext fun i => zero_add _)
  mul_one x := Weyl.ext (mul_one _) (funext fun i => add_zero _)
  inv_mul_cancel x := by
    refine Weyl.ext (inv_mul_cancel _) ?_
    funext i
    change x.b (x.p.symm (x.p i)) + x.b i = 0
    rw [Equiv.symm_apply_apply,CharTwo.add_self_eq_zero]

def signBit (b : Bit) : ℤ := 1 - 2*(b.val : ℤ)

theorem signBit_add : ∀ a b, signBit (a+b) = signBit a * signBit b := by decide

def weylAction : Action Weyl where
  p g := g.p
  s g i := signBit (g.b i)
  unit g i := (show ∀ a, signBit a = 1 ∨ signBit a = -1 by decide) _
  perm _ _ _ := rfl
  twist _ _ _ := signBit_add _ _
  even g := by
    have h := (mask_parity g.b 0).mp g.even
    simp only [signBit,sub_sub_cancel,← Finset.mul_sum]
    change (∑ i, ((g.b i).val : ℤ)) % 2 = 0 at h
    exact (show ∀ k : ℤ, k % 2 = 0 → (2*k) % 4 = 0 by intro k hk; omega) _ h

def onSubgroup (H : Subgroup Weyl) : Action H where
  p g := g.val.p
  s g := weylAction.s g.val
  unit g := weylAction.unit g.val
  perm _ _ _ := rfl
  twist g h := weylAction.twist g.val h.val
  even g := weylAction.even g.val

end Qdp
