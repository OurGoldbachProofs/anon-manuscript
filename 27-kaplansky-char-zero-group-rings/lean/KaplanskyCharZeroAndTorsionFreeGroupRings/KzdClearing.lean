import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdTranslate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

theorem clearBand {x w} (h : x ∈ band w) :
    ∃ p : Lattice, 0 ≤ p ∧ sh p*x ∈ polyBand w := by
  induction h using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨⟨i,j,k⟩,t,ht,rfl⟩ := ha
    let u : Lattice := (max 0 (-i),max 0 (-j),max 0 (-k))
    have p : 0 ≤ u := ⟨le_max_left _ _,le_max_left _ _,le_max_left _ _⟩
    have q : 0 ≤ u+(i,j,k) := by
      simp [u,Prod.le_def]; omega
    refine ⟨u,p,?_⟩
    rw [← mul_assoc,← shAdd]
    exact positiveKeep (positiveTranslate q) (polyMem ht)
  | zero => exact ⟨0,le_rfl,by simp⟩
  | add a b _ _ ih jh =>
    obtain ⟨p,hp,pa'⟩ := ih
    obtain ⟨q,hq,qb⟩ := jh
    refine ⟨p+q,add_nonneg hp hq,?_⟩
    rw [mul_add,shAdd] 
    apply (polyBand w).add_mem
    · rw [(shComm p q).eq, mul_assoc]
      exact positiveKeep (positiveTranslate hq) pa'
    · rw [mul_assoc]
      exact positiveKeep (positiveTranslate hp) qb
  | neg a _ ih =>
    obtain ⟨p,hp,ha⟩ := ih
    exact ⟨p,hp,by rw [mul_neg]; exact (polyBand w).neg_mem ha⟩

theorem initialNonzero {w x} (h : initial w x) : x ≠ 0 := by
  intro eq
  obtain ⟨i,rfl,hi⟩ := h
  rw [eq,zero_sub,binNeg] at hi
  obtain ⟨p,hp,h⟩ := clearBand hi
  have k := positiveTranslate hp (polyMem (le_refl (level i)))
  apply lowExcluded i
  simpa only [sub_sub_cancel] using (polyBand _).sub_mem h k

end KaplanskyCharZeroAndTorsionFreeGroupRings
