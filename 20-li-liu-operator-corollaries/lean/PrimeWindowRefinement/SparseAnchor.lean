module
public import PencilFrame

@[expose] public section
namespace PrimeWindowRefinement

/-- A row specifies its lower endpoint up to bounded multiplicity. -/
theorem sparse_degree {z s ρ : ℝ} (budget : z+s ≤ 6) (loss : 2-z ≤ ρ)
    (pos : 0 ≤ ρ) : s-ρ ≤ 4 ∧ s-ρ ≤ 6-z := by
  constructor <;> linarith

theorem sparse_cost {z S : ℝ} (hz : z ≤ 6) (hs : S ≤ 4)
    (fit : S ≤ 6-z ∨ S ≤ 1) :
    z+4*S ≤ 18 ∧ 3*z+15*S-4 ≤ 62 := by
  rcases fit with h|h <;> constructor <;> linarith

theorem block_progress {D m S H : ℝ} (hd : D > 182)
    (hm : m ≤ 4*D/5) (hs : S ≤ 4) (hp : 0 < S) :
    D-m-7*S > 2*S ∧ H+(D-m-7*S)+2*S-H-(D-m) < -(4*S) := by
  constructor <;> linarith

theorem small_product {D H m B S q r : ℝ}
    (hb : B = D-m) (hh : H ≤ D-44)
    (hs : S ≤ 4) (hq : q ≤ 5*S) (hr : r ≤ 5*S) :
    H+q+r < m+B := by linarith

theorem shorten_error {S H g B : ℝ}
    (hg : H-S ≤ g) (h : g ≤ H) :
    max S (g+2*S-H) - g ≤ 2*S-H ∧ max S (g+2*S-H)-B ≤ 2*S-B := by
  rcases max_choice S (g+2*S-H) with e|e <;> rw [e] <;> constructor <;> linarith

theorem real_comparison {a b g x y p q : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hg : g ≠ 0)
    (eqn : a*b*g*(x-y) = a*b*(p-q)) :
    x-y = (p-q)/g := by
  apply (eq_div_iff hg).mpr
  apply mul_left_cancel₀ (mul_ne_zero ha hb)
  rw [← eqn]
  ring

theorem residual_height {D m S : ℝ} (hd : D > 182) (hs : S ≤ 4)
    (hm : m ≤ 4*D/5) :
    2*S + m - min m (D-44) ≤ 16 := by
  rcases min_choice m (D-44) with e|e <;> rw [e] <;> linarith

theorem next_density {z S s z₂ ρ : ℝ} (budget : z₂+s ≤ 2*(z+4*S)-2)
    (rows : z+S-z₂ ≤ ρ) (pos : 0 ≤ z₂) :
    2*s-ρ ≤ 3*z+15*S-4 := by linarith

theorem second_expense {S J h T E r : ℝ} (hs : S ≤ 4)
    (pairs : h+J ≤ 62) (hj : 0 ≤ h) (he : E ≤ 2*S+h+T)
    (hr : r ≤ 3*S+J) : r ≤ 74 ∧ E+r-T ≤ 82 := by
  constructor <;> linarith

theorem early_window {D m : ℝ} (hd : 182 < D) (lo : 12*D/25 ≤ m)
    (hi : m ≤ 49*D/91) :
    62 < m ∧ m+8+62 < D ∧ m < D-44 ∧ D+76 < 3*m ∧ 84 < D-m ∧
    74+82+4 < D := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem late_window {D m : ℝ} (hd : 182 < D) (lo : 49*D/91 ≤ m)
    (hi : m ≤ 4*D/5) :
    D+14 < 2*m ∧ 16+12+2 < D-m ∧ 16+24+4 < D := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem contact_limit {D m : ℝ} (left : m+84 < D)
    (right : D+14 < 2*m) : 182 < D := by linarith

#print axioms sparse_degree
#print axioms sparse_cost
#print axioms block_progress
#print axioms small_product
#print axioms shorten_error
#print axioms real_comparison
#print axioms residual_height
#print axioms next_density
#print axioms second_expense
#print axioms early_window
#print axioms late_window
#print axioms contact_limit

end PrimeWindowRefinement
