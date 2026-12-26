import GraphMatroidUltimateCore.ShearKeys

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

/-- Slopes satisfying the commutation law in all three regular projections. -/
structure ShearBase (p : ℕ) [Fact p.Prime] where
  d : (ZMod p)
  β : (ZMod p)
  δ : (ZMod p)
  m : (ZMod p)
  r : (ZMod p)
  hd : d ≠ 0
  he : 1+d ≠ 0
  hb : β ≠ 0
  hc : δ ≠ 0
  hz : β+δ ≠ 0
  hr : r = (1+m)*β
  hm : d*(r+δ) = m*δ

structure ShearData (p : ℕ) [Fact p.Prime] extends ShearBase p where
  γ : (ZMod p)
  s : (ZMod p)
  u : (ZMod p)
  w : (ZMod p)
  U : (ZMod p)
  W : (ZMod p)

instance : Finite (ShearBase p) := by
  refine Finite.of_injective (fun a : ShearBase p => (a.d,a.β,a.δ,a.m,a.r)) ?_
  intro a b h
  cases a
  cases b
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

def shearSplit (p : ℕ) [Fact p.Prime] : ShearData p ≃
    ShearBase p × (ZMod p) × (ZMod p) × (ZMod p) × (ZMod p) × (ZMod p) × (ZMod p) where
  toFun a := (a.toShearBase,a.γ,a.s,a.u,a.w,a.U,a.W)
  invFun := fun ⟨a,g,s,u,w,U,W⟩ => ⟨a,g,s,u,w,U,W⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite (ShearData p) := Finite.of_equiv _ (shearSplit p).symm

theorem shearData_card (p : ℕ) [Fact p.Prime] :
    Nat.card (ShearData p) = Nat.card (ShearBase p) * p^6 := by
  rw [Nat.card_congr (shearSplit p)]
  simp only [Nat.card_prod,Nat.card_zmod]
  ring

def shearFirst (a : ShearData p) := shearT a.d a.m a.u a.w
def shearSecond (a : ShearData p) := shearL a.β a.γ a.δ a.r a.s a.U a.W

theorem shearRegular (a : ShearData p) : regularFlag (shearFirst a) (shearSecond a) :=
  ⟨⟨rfl,rfl,rfl,rfl⟩,a.hb,a.hc,a.hz⟩

theorem shearUnique (a b : ShearData p) (ht : shearFirst a = shearFirst b)
    (hl : shearSecond a = shearSecond b) : a = b := by
  rcases a with ⟨⟨d,β,δ,m,r,hd,he,hb,hc,hz,hr,hm⟩,g,s,u,w,U,W⟩
  rcases b with ⟨⟨D,B,F,M,R,hD,hE,hB,hC,hZ,hR,hM⟩,G,S,t,v,T,V⟩
  simp only [shearFirst,shearT,shearSecond,shearL,CubeKey.mk.injEq,
    Prod.mk.injEq,true_and,and_true] at ht hl
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ht
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hl
  rfl

theorem shearDifferent (a : ShearData p) : a.m ≠ a.d := by
  intro h
  have hx : a.d * a.r = 0 := by
    have hm := a.hm
    rw [h] at hm
    linear_combination hm
  exact (mul_ne_zero a.hd (by rw [a.hr,h]; exact mul_ne_zero a.he a.hb)) hx

end
end GraphMatroidUltimate
