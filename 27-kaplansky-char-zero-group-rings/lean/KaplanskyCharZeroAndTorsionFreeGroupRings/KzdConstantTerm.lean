import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdClearing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

theorem tailBound (s : Sheet) : tailP s ∈ band 0 := by
  have h : 0 ≤ edgeWt s := by cases s <;> decide
  exact bandMono h (initMem (tailStarts s))

theorem sheetBound (s : Sheet) : basisP (repP s) ∈ band 0 := by
  have e : (1 : BinaryRing) ∈ band 0 := tailBound .e
  have a : ua ∈ band 0 := tailBound .a
  have b : vb ∈ band 0 := tailBound .b
  cases s
  · exact e
  · change basisP pa ∈ _
    simpa only [ua, sub_add_cancel] using (band _).add_mem a e
  · change basisP pb ∈ _
    simpa only [vb, sub_add_cancel] using (band _).add_mem b e
  · change basisP pc ∈ _
    rw [pcExpand]
    exact (band _).add_mem ((band _).add_mem ((band _).add_mem e a) b) (tailBound .c)

theorem allBound (x : BinaryRing) : x ∈ band 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact (band _).zero_mem
  | add a b ha hb => exact (band _).add_mem ha hb
  | single g r =>
    rcases (by decide : ∀ t : ZMod 2, t=0 ∨ t=1) r with rfl|rfl
    · simp
    rcases g with ⟨⟨i,j,k⟩,s⟩
    have h := shStable (i-k,j+k,-k) (sheetBound s)
    rw [sh, basisProduct] at h
    have e : vectorP (i-k,j+k,-k) * repP s = ⟨(i,j,k),s⟩ := by
      change times _ _ = _
      simp [vectorP, transP, times, repP, turn, compose, twistLeft]
    rw [e] at h
    exact h

theorem initialExists {x : BinaryRing} (ne : x ≠ 0) : ∃ w, initial w x := by
  obtain ⟨p,_,hp⟩ := clearBand (allBound x)
  have eq : sh (-p) * (sh p * x) = x := by
    rw [← mul_assoc, ← shAdd, neg_add_cancel, shZero, one_mul]
  have nz : sh p * x ≠ 0 := by
    intro e
    rw [e,mul_zero] at eq
    exact ne eq.symm
  obtain ⟨w,h⟩ := polyLeading hp nz
  exact ⟨w,eq ▸ shiftInitial (-p) h⟩

end KaplanskyCharZeroAndTorsionFreeGroupRings
