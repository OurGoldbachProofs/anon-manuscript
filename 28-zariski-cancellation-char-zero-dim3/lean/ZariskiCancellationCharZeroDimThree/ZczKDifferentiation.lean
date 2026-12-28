import ZariskiCancellationCharZeroDimThree.ZczKFormulas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Cubic

noncomputable section

variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R] (D : Vec K R)
    {a b c w r : R}

theorem dTwo : D 2 = 0 := by simpa using D.map_natCast 2
theorem dThree : D 3 = 0 := by simpa using D.map_natCast 3

theorem firstIntegral (h : a^2*c = b^2+a-r)
    (ha : D a = dx a b w r) (hb : D b = dy a b c w r)
    (hc : D c = dz a b c w) (hw : D w = dw a b c w) :
    D (capZ a b c w) = 0 := by
  unfold capZ
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    dTwo, D.map_one_eq_zero, nsmul_eq_mul, ha, hb, hc, hw]
  rw [show r = b^2+a-a^2*c by rw [h]; ring]
  unfold dy dz dx dw capL capY capZ capB
  ring

set_option maxHeartbeats 900000 in
theorem secondIntegral (h : a^2*c = b^2+a-r)
    (ha : D a = dx a b w r) (hb : D b = dy a b c w r)
    (hc : D c = dz a b c w) (hw : D w = dw a b c w) :
    D (capB a b c w) = 0 := by
  unfold capB
  simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    dTwo, dThree, nsmul_eq_mul, ha, hb, hc, hw]
  rw [show r = b^2+a-a^2*c by rw [h]; ring]
  unfold dy dz dx dw capL capY capZ capB
  ring

theorem firstVelocity (ha : D a = dx a b w r) (hb : D b = dy a b c w r)
    (hw : D w = dw a b c w) : D (capY a b w) = 2*r*capZ a b c w := by
  unfold capY
  rw [map_add, Derivation.leibniz, ha, hb, hw, smul_eq_mul, smul_eq_mul, dy]
  ring

end

end ZariskiCancellationCharZeroDimThree.Cubic
