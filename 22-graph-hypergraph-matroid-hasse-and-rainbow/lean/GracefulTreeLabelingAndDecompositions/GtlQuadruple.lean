import GracefulTreeLabelingAndDecompositions.GtlModels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

-- Pair the shortest and longest legs. Equal middle legs form a rooted
-- two-copy bouquet, so no midpoint-zero assumption on a path is used.
def quadruple (p q r s : ℕ) : Model :=
  if p = s then ⟨_,equalLegs 4 p⟩
  else if q = r then ⟨_,onPair (p+1) (s+1) (equalLegs 2 q) none⟩
  else ⟨_,onPair (p+1) (s+1) (arm (q+1+(r+1))) (⟨q+1,by omega⟩ : Fin (q+1+(r+1)+1))⟩

theorem four_spider {p q r s : ℕ} (u : p ≤ q) (v : q ≤ r) (w : r ≤ s) :
    Graceful (quadruple p q r s).graph (p+q+r+s+4) := by
  unfold quadruple
  by_cases a : p = s
  · rw [ite_eq_left a]
    rw [show p+q+r+s+4 = (3+1)*(p+1) by omega]
    exact equal_legs 3 p
  · rw [ite_eq_right a]
    by_cases b : q = r
    · rw [ite_eq_left b]
      obtain ⟨g,h,z⟩ := equal_legs_zero 1 q
      rw [show p+q+r+s+4 = p+1+(s+1)+(1+1)*(q+1) by omega]
      exact attach_pair (by omega : p+1 < s+1) h z
    · rw [ite_eq_right b]
      rw [show p+q+r+s+4 = p+1+(s+1)+(q+1+(r+1)) by omega]
      exact join_unequal (by omega : p+1 < s+1) (by omega : q+1 < r+1)

theorem four_arm_tree {V : Type} {G : SimpleGraph V} {p q r s : ℕ}
    (u : p ≤ q) (v : q ≤ r) (w : r ≤ s) (e : Matches G (quadruple p q r s)) :
    Graceful G (p+q+r+s+4) := realize_model e (four_spider u v w)

end GracefulTreeLabelingAndDecompositions
