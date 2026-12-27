import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdAdvance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

theorem binSquare (x : BinaryRing) : (x-1)*(x-1)=x*x-1 := by
  rw [sub_mul, mul_sub, mul_one, one_mul]
  simp only [sub_eq_add_neg, binNeg]
  rw [add_assoc, ← add_assoc x, binTwo, zero_add]

theorem uSquare : ua*ua=xa := by
  rw [ua, binSquare, basisProduct]
  rfl

theorem vSquare : vb*vb=yb := by
  rw [vb, binSquare, basisProduct]
  rfl

theorem tailStarts (s : Sheet) : initial (edgeWt s) (tailP s) := by
  simpa only [levelBase, atomBase] using starts (0,0,0,s)

theorem actionA : actsP wa ua := by
  apply advanceAll pa (by decide) le_rfl
  intro s
  change initial _ (ua * tailP s)
  cases s
  · rw [tailP, edgeWt, add_zero, mul_one]
    exact tailStarts .a
  · change initial wx (ua*ua)
    rw [uSquare]
    simpa only [edgeWt,tailP, add_zero, mul_one] using actionX.2 (tailStarts .e)
  · exact tailStarts .c
  · change initial (wa+(wa+wb)) (ua*(ua*vb))
    rw [← mul_assoc, uSquare, ← add_assoc]
    exact actionX.2 (tailStarts .b)

theorem swapError : vb*ua = ua*vb + dz*basisP pc := by
  have h : basisP pb * basisP pa = sh (0,0,1) * basisP pc := by
    rw [sh, basisProduct, basisProduct]
    rfl
  rw [vb,ua,dz,sub_mul,mul_sub,h,sub_mul,one_mul,mul_one,sub_mul, mul_sub, basisProduct]
  simp only [one_mul, mul_one, pc]
  abel

theorem pcExpand : basisP pc = 1 + ua + vb + ua*vb := by
  rw [pc, ← basisProduct, ua, vb]
  noncomm_ring

end KaplanskyCharZeroAndTorsionFreeGroupRings
