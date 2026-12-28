import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

/-- The normal form a^n b^m c^l x^k of Kobayashi and Watanabe (99). -/
structure Brauer64 where
  n : ZMod 2
  m : ZMod 2
  l : ZMod 8
  k : ZMod 2

def brauerWeight (n m : ZMod 2) : ZMod 8 :=
  3 ^ n.val * 5 ^ m.val

theorem brauerWeight_add :
    ∀ n m p q, brauerWeight (n+p) (m+q) = brauerWeight n m * brauerWeight p q := by
  decide +kernel

theorem brauerWeight_square :
    ∀ n m, brauerWeight n m * brauerWeight n m = 1 := by
  decide +kernel

theorem brauerBit_double : ∀ r : ZMod 2, r + r = 0 := by decide +kernel

def brauerMul (g h : Brauer64) : Brauer64 :=
  ⟨g.n + h.n, g.m + h.m, g.l * brauerWeight h.n h.m + h.l, g.k + h.k + h.n*g.m⟩

def brauerInv (g : Brauer64) : Brauer64 :=
  ⟨g.n,g.m,-g.l * brauerWeight g.n g.m,g.k + g.n*g.m⟩

theorem brauerMul_assoc (g h i : Brauer64) :
    brauerMul (brauerMul g h) i = brauerMul g (brauerMul h i) := by
  simp only [brauerMul, Brauer64.mk.injEq, brauerWeight_add]
  refine ⟨add_assoc .., add_assoc .., ?_, ?_⟩ <;> ring

instance brauerGroup : Group Brauer64 where
  one := ⟨0,0,0,0⟩
  mul := brauerMul
  inv := brauerInv
  mul_assoc := brauerMul_assoc
  one_mul g := by
    change brauerMul ⟨0,0,0,0⟩ g = g
    cases g
    simp [brauerMul]
  mul_one g := by
    change brauerMul g ⟨0,0,0,0⟩ = g
    have h : brauerWeight 0 0 = 1 := by decide +kernel
    cases g
    simp [brauerMul,h]
  inv_mul_cancel g := by
    change brauerMul (brauerInv g) g = ⟨0,0,0,0⟩
    simp only [brauerMul, brauerInv, Brauer64.mk.injEq, brauerBit_double, mul_assoc,
      brauerWeight_square, mul_one, neg_add_cancel, true_and]
    rw [add_comm g.k (g.n*g.m), add_assoc (g.n*g.m) g.k g.k, brauerBit_double, add_zero, brauerBit_double]

def brauerNormalForm : (ZMod 2 × ZMod 2 × ZMod 8 × ZMod 2) ≃ Brauer64 where
  toFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩
  invFun g := (g.n,g.m,g.l,g.k)
  left_inv _ := rfl
  right_inv _ := rfl

instance brauerFintype : Fintype Brauer64 := Fintype.ofEquiv _ brauerNormalForm

theorem card_brauer64 : Fintype.card Brauer64 = 64 := by
  rw [← Fintype.card_congr brauerNormalForm]
  simp [ZMod.card]

end NoetherCalogeroMoserAndBrauerObstructions
