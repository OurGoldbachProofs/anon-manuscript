import ZariskiCancellationCharZeroDimThree.ZczKVector
import ZariskiCancellationCharZeroDimThree.ZczKNil

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Cubic

noncomputable section

variable (k : Type) [CommRing k]

theorem shearY :
    ∃ D : Vec k (A k), IsLND D ∧ D (x k) = 0 ∧ D (y k) = x k^2 ∧
      D (t k) = 0 ∧ D (w k) = 0 := by
  obtain ⟨D,hx,hy,hz,ht,hw⟩ := tangent (k := k) 0 (x k^2) (2*y k) 0 0 (by ring)
  have ha := Dies.zero hx
  have hb : Dies D (y k) := Dies.back (by rw [hy]; exact ha.pow _)
  have hc : Dies D (z k) := Dies.back (by rw [hz]; exact (Dies.num 2).mul hb)
  exact ⟨D, lndCriterion D ha hb hc (Dies.zero ht) (Dies.zero hw), hx,hy,ht,hw⟩

theorem shearT :
    ∃ D : Vec k (A k), IsLND D ∧ D (x k) = 0 ∧ D (y k) = 0 ∧
      D (t k) = x k^2 ∧ D (w k) = 0 := by
  obtain ⟨D,hx,hy,hz,ht,hw⟩ := tangent (k := k) 0 0 (3*t k^2) (x k^2) 0 (by ring)
  have ha := Dies.zero hx
  have hd : Dies D (t k) := Dies.back (by rw [ht]; exact ha.pow _)
  have hc : Dies D (z k) := Dies.back (by rw [hz]; exact (Dies.num 3).mul (hd.pow _))
  exact ⟨D, lndCriterion D ha (Dies.zero hy) hc hd (Dies.zero hw), hx,hy,ht,hw⟩

theorem shearW :
    ∃ D : Vec k (A k), IsLND D ∧ D (x k) = 0 ∧ D (y k) = 0 ∧
      D (t k) = 0 ∧ D (w k) = 1 := by
  obtain ⟨D,hx,hy,hz,ht,hw⟩ := tangent (k := k) 0 0 0 0 1 (by ring)
  have h : Dies D (w k) := Dies.back (by rw [hw]; exact Dies.one)
  exact ⟨D, lndCriterion D (Dies.zero hx) (Dies.zero hy) (Dies.zero hz) (Dies.zero ht) h,
    hx,hy,ht,hw⟩

end

end ZariskiCancellationCharZeroDimThree.Cubic
