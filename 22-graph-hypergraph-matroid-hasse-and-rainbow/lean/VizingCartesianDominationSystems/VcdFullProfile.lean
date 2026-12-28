import VizingCartesianDominationSystems.VcdAggregate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

def Direction (x u y v d : ℚ) : Prop :=
  0 < x ∧ x ≤ u ∧ u ≤ 1 ∧ 2+y-x ≤ 3*d ∧ 3+y-2*u+u*y ≤ 4*d ∧
  x+v*(1-x) ≤ d ∧ 2-x ≤ 3*d ∧ 3-2*u ≤ 4*d ∧ y ≤ d ∧ 1 ≤ 2*d

def BothOrders (x u y v d : ℚ) : Prop :=
  Direction x u y v d ∧ Direction y v x u d

theorem ak_dual {x u y v d : ℚ} (h : BothOrders x u y v d) : 2/3 ≤ d := by
  linarith only [h.1.2.2.2.1,h.2.2.2.2.1]

theorem diagonal (p : ℚ) (hp : 0 < p) (hi : p ≤ 1/3) :
    BothOrders p (1/2) p (1/2) (2/3) := by
  have h : Direction p (1/2) p (1/2) (2/3) := by
    unfold Direction
    refine ⟨hp,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  exact ⟨h,h⟩

theorem ak_primal (p : ℚ) (hp : 0 < p) (hi : p ≤ 1/3) :
    ∃ a b w, Aggregate 1 p p (1-p) a b w ∧ 2*p ≤ 3*a+b ∧
      2*(1-p) ≤ 4*w+b ∧ a+b+w = 2/3 := by
  refine ⟨p-p*p,p*p,2/3-p,?_,?_,?_,?_⟩
  · unfold Aggregate
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith
  · nlinarith
  · nlinarith
  · ring

theorem independent_ceiling (c : ℚ)
    (h : ∀ x u y v d, BothOrders x u y v d → c ≤ d) : c ≤ 2/3 :=
  h _ _ _ _ _ (diagonal (1/4) (by norm_num) (by norm_num))

end VizingCartesianDominationSystems
