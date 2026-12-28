import ZariskiCancellationCharZeroDimThree.ZczKVector
import ZariskiCancellationCharZeroDimThree.ZczKTriangular

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Cubic

noncomputable section

variable (k : Type) [CommRing k]

theorem dubouloz :
    ∃ D : Vec k (A k), IsLND D ∧ D (x k) = 4*(-t k^3)*(y k+x k*w k) ∧ D (t k) = 0 := by
  let a := x k
  let b := y k
  let c := z k
  let u := w k
  let r := -t k^3
  have h : a^2*c = b^2+a-r := by rw [show r = -t k^3 from rfl, sub_neg_eq_add]; exact relation k
  obtain ⟨D,ha,hb,hc,ht,hw⟩ := tangent (k := k) (dx a b u r) (dy a b c u r)
    (dz a b c u) 0 (dw a b c u) (by
      rw [mul_zero, add_zero]
      exact tangent_eq a b c u r h)
  have hr : D r = 0 := by
    dsimp only [r]
    rw [map_neg, Derivation.leibniz_pow, ht, smul_zero, smul_zero, neg_zero]
  obtain ⟨hi,hj,hl,hn⟩ := triangular D h hr ha hb hc hw
  exact ⟨D, lndCriterion D hi hj hl (Dies.zero ht) hn, ha, ht⟩

end

end ZariskiCancellationCharZeroDimThree.Cubic
