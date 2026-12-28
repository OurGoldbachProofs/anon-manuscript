import ZariskiCancellationCharZeroDimThree.ZczKNil
import ZariskiCancellationCharZeroDimThree.ZczKDifferentiation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Cubic

noncomputable section

variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R] (D : Vec K R)
    {a b c w r : R}

theorem triangular (h : a^2*c = b^2+a-r) (hr : D r = 0)
    (ha : D a = dx a b w r) (hb : D b = dy a b c w r)
    (hc : D c = dz a b c w) (hw : D w = dw a b c w) :
    Dies D a ∧ Dies D b ∧ Dies D c ∧ Dies D w := by
  have hv := Dies.zero (firstIntegral D h ha hb hc hw)
  have hd := Dies.zero (secondIntegral D h ha hb hc hw)
  have h2 : Dies D 2 := Dies.num 2
  have h4 : Dies D 4 := Dies.num 4
  have hu : Dies D (capY a b w) := by
    apply Dies.back
    rw [firstVelocity D ha hb hw]
    exact (h2.mul (Dies.zero hr)).mul hv
  have hw' : Dies D w := by
    apply Dies.back
    rw [hw, dw, capL]
    exact (hv.mul (hv.add Dies.one)).add ((h2.mul hu).mul hd)
  have ha' : Dies D a := by
    apply Dies.back
    rw [ha, dx]
    exact (h4.mul (Dies.zero hr)).mul hu
  have hm := (hv.mul (hv.add Dies.one)).add ((h2.mul hu).mul hd)
  refine ⟨ha', ?_, ?_, hw'⟩
  · apply Dies.back
    rw [hb, dy, ← ha]
    have hi : Dies D (D a) := by rw [ha, dx]; exact (h4.mul (Dies.zero hr)).mul hu
    exact (((h2.mul (Dies.zero hr)).mul hv).sub (hi.mul hw')).sub (ha'.mul hm)
  · apply Dies.back
    rw [hc, dz]
    exact ((h2.neg.mul hv).mul hd).add ((h2.mul hw').mul hm)

end

end ZariskiCancellationCharZeroDimThree.Cubic
