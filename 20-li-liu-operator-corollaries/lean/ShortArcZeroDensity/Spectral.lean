module

public import ShortArcZeroDensity.Band

@[expose] public section
namespace ShortArcZeroDensity

/-- j is log_X of the inverse window length. -/
noncomputable def theta (j : ℝ) : ℝ := max (5/8) (min (2/3) (3/5+j/2))
noncomputable def cut (β j : ℝ) : ℝ :=
  max j (max (β-theta j-2*j) (β-1-j))
noncomputable def jopt (β : ℝ) : ℝ :=
  min ((β-5/8)/3) (2*(β-3/5)/7)

theorem convert_Q (j F : ℝ) (a : 1/4 ≤ F) (b : min (1/3) (1/5+2*j/2) ≤ F) :
    (5-F)/2 ≤ 3-theta j := by
  unfold theta
  have h : min (2/3 : ℝ) (3/5+j/2) ≤ (1+F)/2 := by
    rcases le_total (1/3 : ℝ) (1/5+2*j/2) with h|h
    · rw [min_eq_left h] at b; exact min_le_of_left_le (by linarith)
    · rw [min_eq_right h] at b; exact min_le_of_right_le (by linarith)
  linarith [max_le (show (5/8 : ℝ) ≤ (1+F)/2 by linarith) h]

theorem theta_mono : Monotone theta := by
  intro a b h
  unfold theta
  exact max_le_max le_rfl (min_le_min le_rfl (by linarith))

theorem optimal_lower (β j : ℝ) : jopt β ≤ cut β j := by
  unfold cut jopt theta
  by_cases h : min (2/3 : ℝ) (3/5+j/2) ≤ 5/8
  · rw [max_eq_left h]
    apply min_le_of_left_le
    by_cases h' : (β-5/8)/3 ≤ j
    · exact le_max_of_le_left h'
    exact le_max_of_le_right (le_max_of_le_left (by linarith))
  rw [max_eq_right (le_of_not_ge h)]
  apply min_le_of_right_le
  by_cases h' : 2*(β-3/5)/7 ≤ j
  · exact le_max_of_le_left h'
  exact le_max_of_le_right (le_max_of_le_left (by
    linarith [min_le_right (2/3 : ℝ) (3/5+j/2)]))

theorem optimum {β : ℝ} (lo : 5/8 ≤ β) (hi : β ≤ 1) :
    0 ≤ jopt β ∧ jopt β ≤ 4/35 ∧ cut β (jopt β) = jopt β := by
  have h₁ : 0 ≤ jopt β := by unfold jopt; exact le_min (by linarith) (by linarith)
  have h₂ : jopt β ≤ 4/35 := by unfold jopt; exact min_le_of_right_le (by linarith)
  refine ⟨h₁,h₂, le_antisymm ?_ (le_max_left _ _)⟩
  refine max_le le_rfl (max_le ?_ (by linarith))
  unfold theta
  rcases le_total ((β-5/8)/3) (2*(β-3/5)/7) with h|h
  · have he : jopt β = (β-5/8)/3 := min_eq_left h
    linarith [le_max_left (5/8 : ℝ) (min (2/3) (3/5+jopt β/2))]
  · have he : jopt β = 2*(β-3/5)/7 := min_eq_right h
    rw [min_eq_right (by linarith : 3/5+jopt β/2 ≤ 2/3)]
    linarith [le_max_right (5/8 : ℝ) (3/5+jopt β/2)]

theorem switch (β : ℝ) : 2*(β-3/5)/7 < (β-5/8)/3 ↔ 31/40 < β := by
  constructor <;> intro h <;> linarith

theorem central : 1 + cut 1 (jopt 1) = 39/35 ∧ (39/35 : ℝ) < 9/8 := by
  rw [(optimum (β := 1) (by norm_num) le_rfl).2.2]
  unfold jopt
  norm_num

theorem band : theta (1/8) = 53/80 ∧ theta (4/35) = 23/35 := by
  unfold theta
  norm_num

noncomputable def twin (η : ℝ) := max (η/2) (η-1+theta (1-η))

theorem crossover (η : ℝ) :
    max (η/2) (η-3/8) < twin η ↔ 2/3 < η ∧ η < 19/20 := by
  unfold twin theta
  constructor
  · intro h
    have hm := lt_of_not_ge (show ¬ η-1+max (5/8) (min (2/3) (3/5+(1-η)/2)) ≤
        max (η/2) (η-3/8) from fun k => (not_lt_of_ge (max_le (le_max_left _ _) k)) h)
    have hx := lt_of_le_of_lt (le_max_left _ _) hm
    have hy := lt_of_le_of_lt (le_max_right _ _) hm
    rcases le_total (5/8 : ℝ) (min (2/3) (3/5+(1-η)/2)) with hb|hb
    · rw [max_eq_right hb] at hx hy
      constructor <;> linarith [min_le_left (2/3 : ℝ) (3/5+(1-η)/2),
        min_le_right (2/3 : ℝ) (3/5+(1-η)/2)]
    · rw [max_eq_left hb] at hy
      linarith
  · rintro ⟨lo,hi⟩
    apply lt_max_of_lt_right
    have hm := le_max_right (5/8 : ℝ) (min (2/3) (3/5+(1-η)/2))
    rcases le_total (2/3 : ℝ) (3/5+(1-η)/2) with hb|hb
    · rw [min_eq_left hb] at hm ⊢; exact max_lt (by linarith) (by linarith)
    · rw [min_eq_right hb] at hm ⊢; exact max_lt (by linarith) (by linarith)

theorem critical_shift : twin (3/4) = 5/12 := by
  unfold twin theta
  norm_num

#print axioms convert_Q
#print axioms theta_mono
#print axioms optimal_lower
#print axioms optimum
#print axioms switch
#print axioms central
#print axioms band
#print axioms crossover
#print axioms critical_shift

end ShortArcZeroDensity
