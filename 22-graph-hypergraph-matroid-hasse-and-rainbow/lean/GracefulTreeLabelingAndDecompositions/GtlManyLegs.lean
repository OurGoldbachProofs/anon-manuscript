import GracefulTreeLabelingAndDecompositions.GtlModels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

-- Arbitrarily many equal legs with two additional unequal legs.
def two_anomalies (d n p q : ℕ) :=
  onPair (p+1) (q+1) (equalLegs (d+1) n) none

theorem paired_extension {p q : ℕ} (u : p < q) (d n : ℕ) :
    Graceful (two_anomalies d n p q) (p+1+(q+1)+(d+1)*(n+1)) := by
  obtain ⟨g,h,z⟩ := equal_legs_zero d n
  exact attach_pair (by omega : p+1 < q+1) h z

theorem equal_odd_extension {p : ℕ} (u : p%2 = 0) (d n : ℕ) :
    Graceful (two_anomalies d n p p) (p+1+(p+1)+(d+1)*(n+1)) := by
  obtain ⟨g,h,z⟩ := equal_legs_zero d n
  obtain ⟨_,_,r,t⟩ := path_equal_odd (by omega : (p+1)%2 = 1)
  exact amalgamate_zero r h t z

end GracefulTreeLabelingAndDecompositions
