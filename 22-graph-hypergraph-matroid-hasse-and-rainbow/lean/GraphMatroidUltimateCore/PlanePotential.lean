import GraphMatroidUltimateCore.PlaneValues
import GraphMatroidUltimateCore.PlaneDiagonal

namespace GraphMatroidUltimate
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def planeApply (g : PlaneMat K) (x : K × K) : K × K :=
  (g.1*x.1+g.2.1*x.2,g.2.2.1*x.1+g.2.2.2*x.2)

def planeProfile (A B C u v : K) (x : K × K) :=
  planeValue A B C x.1 x.2 / 2 + u*x.1 + v*x.2

def planeSymbol (A B C r s : K) (g : PlaneMat K) (x : K × K) :=
  let y := planeApply g x
  (y.1*(A*x.1+B*x.2)+y.2*(B*x.1+C*x.2))/2+r*x.1+s*x.2

def planeResidual (A B C u v r s : K) (g : PlaneMat K) (x y : K × K) :=
  let q := planeProfile A B C u v
  let S := planeSymbol A B C r s g
  (S x+q (-(planeApply g x))) + (S y+q y) - S (x+y) +
    (x.1*y.2-x.2*y.1)/2 - q (y-planeApply g x)

theorem planeResidualTwice (hp : 3 ≤ p) (A B C u v r s : K) (g : PlaneMat K) (x y : K × K) :
    2*planeResidual A B C u v r s g x y =
      (1-(A*g.2.1+B*(g.2.2.2-g.1)-C*g.2.2.1))*(x.1*y.2-x.2*y.1) := by
  have hn := GraphMatroidFrontier.twoUnit hp
  simp only [planeResidual,planeSymbol,planeProfile,planeApply,planeValue,
    Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  field_simp
  ring

theorem planePotentialCriterion (hp : 3 ≤ p) (A B C u v r s : K) (g : PlaneMat K) :
    (∀ x y, planeResidual A B C u v r s g x y = 0) ↔
      A*g.2.1+B*(g.2.2.2-g.1)-C*g.2.2.1=1 := by
  constructor
  · intro h
    have e := planeResidualTwice hp A B C u v r s g (1,0) (0,1)
    rw [h] at e
    simp only [mul_zero,sub_zero,mul_one] at e
    exact (sub_eq_zero.mp e.symm).symm
  · intro h x y
    apply (mul_eq_zero.mp ?_).resolve_left (GraphMatroidFrontier.twoUnit hp)
    rw [planeResidualTwice hp,h,sub_self,zero_mul]

end
end GraphMatroidUltimate
