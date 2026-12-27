import SerreConjectureIITrialityAndExceptional.SctGradedCubic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Twisted

open HahnSeries


theorem strictMin (a b c d : Gamma) (hb : a ≤ b) (hc : a ≤ c) (hd : a ≤ d)
    (h : ¬ (b = a ∧ c = a ∧ d = a)) : triple a < b+c+d := by
  unfold triple
  by_cases f : b = a
  · by_cases g : c = a
    · exact add_lt_add_of_le_of_lt (add_le_add hb hc)
        (lt_of_le_of_ne hd (fun e => h ⟨f,g,e.symm⟩))
    exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hb (lt_of_le_of_ne hc (Ne.symm g))) hd
  exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (lt_of_le_of_ne hb (Ne.symm f)) hc) hd

theorem noCancellation {ι : Type} [Fintype ι] (f : ι → FieldOfSeries)
    (i : ι) (hn : f i ≠ 0) (sm : ∀ j, j ≠ i → f j ≠ 0 → (f i).order < (f j).order) :
    ∑ j, f j ≠ 0 := by
  intro e
  apply hn
  rw [← coeff_order_eq_zero]
  have l : (∑ j, f j).coeff (f i).order = 0 := by rw [e]; rfl
  rw [coeff_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at l
  · exact l
  intro j _ ne
  by_cases z : f j = 0
  · rw [z]; rfl
  exact coeff_eq_zero_of_lt_order (sm j ne z)

theorem anisotropic (x : Model) (hx : x ≠ 0) : norm x ≠ 0 := by
  classical
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
  let U := Finset.univ.filter (fun i => x i ≠ 0)
  obtain ⟨i,hi,m⟩ := Finset.exists_min_image U (wt x) ⟨k,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hk⟩⟩
  obtain ⟨hn,he⟩ := leading x i (Finset.mem_filter.mp hi).2
  have min (j : Slot) (h : x j ≠ 0) : wt x i ≤ wt x j :=
    m _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  refine noCancellation (term x) (i,i,i) hn ?_
  intro u ne z
  obtain ⟨ha,hb,hc,ht⟩ := termWeight x u z
  rw [he]
  have e : triple (wt x i) < triple (term x u).order := by
    rw [ht]
    apply strictMin _ _ _ _ (min _ ha) (min _ hb) (min _ hc)
    rintro ⟨a,b,c⟩
    exact ne (Prod.ext (distinct x a) (Prod.ext (distinct x b) (distinct x c)))
  exact lt_of_not_ge fun h => e.not_ge (add_le_add (add_le_add h h) h)

end SerreConjectureIITrialityAndExceptional.Twisted
