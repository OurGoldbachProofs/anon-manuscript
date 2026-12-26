module
public import DualRowWalk

@[expose] public section
namespace SharedPrimeEstimates

/-- In the line alternative keep the actual number of initial labels. -/
theorem line_excluded {A h L J j d lam : ℝ}
    (centres : 0 ≤ d) (count : d-J-2*j ≤ lam)
    (oneLine : A+2*h-L+lam ≤ 2*j)
    (space : L+J+4*j < A+2*h) : False := by linarith

theorem volume_excluded {h E R D d lam : ℝ}
    (centres : 0 ≤ d) (count : d-R ≤ lam) (volume : lam ≤ h+E-D)
    (small : h+E+R < D) : False := by linarith

theorem twist_excluded {D L A E R lam d s : ℝ}
    (count : d-R ≤ lam) (loss : d+2*s=2) (pos : 0 ≤ d)
    (budget : D ≤ R+max 0 (L-D-A+E-lam)+2*s+E-lam)
    (first : E+2*R+2 < D) (second : L+2*E+3*R+2 < 2*D+A) : False := by
  rcases max_choice 0 (L-D-A+E-lam) with h|h <;> rw [h] at budget <;> linarith

theorem walk_from_centre {D m : ℝ}
    (d : 30 < D) (right : m ≤ 93*D/100) :
    m+2 < D ∧ 6 < D ∧ D+8 < 2*D := by
  exact ⟨by linarith, by linarith, by linarith⟩

theorem walk_from_group {D m e : ℝ}
    (d : 30 < D) (left : 9*D/20 ≤ m) (cut : 2*m ≤ D+4)
    (small : 2*e < D-30) :
    let E := 4+m-min m (D-14-e)
    D+10 < 3*m ∧ m+E+8 < D ∧ E+18 < D ∧ D+2*E+26 < 2*D+m := by
  dsimp
  rcases min_choice m (D-14-e) with h|h <;> rw [h] <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem half_contact (D : ℝ) :
    let m := (D+4)/2
    D-m-(4+m-(D-14))-8 = D-30 := by dsimp; ring

theorem linear_tail {D m : ℝ} (d : 1000 ≤ D) (low : 7*D/10 ≤ m)
    (high : m ≤ D-100) :
    2*D-500+10 < 3*m ∧ m+12 < D ∧ 22 < D := by
  exact ⟨by linarith, by linarith, by linarith⟩

#print axioms line_excluded
#print axioms volume_excluded
#print axioms twist_excluded
#print axioms walk_from_centre
#print axioms walk_from_group
#print axioms half_contact
#print axioms linear_tail

end SharedPrimeEstimates
