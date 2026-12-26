import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PrefixCredits

/-- A relaxed first pair is still short. Any overlong child contains
a usable pair consisting of its last two entries. -/
theorem extended_pair {a b D l s : ℝ}
    (hb : b ≤ 2*a) (hl : l < D-a) (hs : 2*s < b) :
    l+s < D ∧ ∀ w : ℝ, w ≤ s → D ≤ l+s+w → a < s+w ∧ s+w < b := by
  refine ⟨by linarith, ?_⟩
  intro w hw htot
  constructor <;> linarith

/-- If the expansion of one factor stalls below twice the upper
endpoint, either two or three pieces remain. -/
theorem four_pieces {b t x y z w : ℝ}
    (ht : t < 2*b) (hc : x+y+z+w ≤ t)
    (hp : b ≤ x+y) (hq : b ≤ z+w) : False := by
  linarith

theorem smallest_piece {t b x y z : ℝ}
    (hs : x+y+z=t) (hl : x ≤ y) (hr : y ≤ z)
    (hp : b ≤ x+y) : 2*b-t ≤ x ∧ x ≤ t/3 := by
  constructor <;> linarith

/-- Keeping one marginal square sum in a periodic fourth moment
avoids having to bound all four entries by the same maximum. -/
theorem two_marginals {a b c d M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hc' : c ≤ M) (hd : d ≤ M) :
    2*a*b*c*d ≤ (a^2+b^2)*M^2 := by
  have hm : 0 ≤ M := le_trans hc hc'
  have hprod : 0 ≤ 2*a*b := mul_nonneg (mul_nonneg zero_le_two ha) hb
  calc
    2*a*b*c*d ≤ 2*a*b*c*M :=
      mul_le_mul_of_nonneg_left hd (mul_nonneg hprod hc)
    _ ≤ 2*a*b*M*M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' hprod) hm
    _ ≤ (a^2+b^2)*M^2 := by
      nlinarith only [mul_nonneg (sq_nonneg (a-b)) (sq_nonneg M)]

theorem middle_range {ρ : ℝ} (hl : 1/4 ≤ ρ) (hu : ρ ≤ 17/50) :
    max 1 (4*ρ) - 3*ρ + 1/4 ≤ 59/100 := by
  rw [max_eq_right (by linarith : 1 ≤ 4*ρ)]
  linarith

end PrefixCredits

#print axioms PrefixCredits.extended_pair
#print axioms PrefixCredits.four_pieces
#print axioms PrefixCredits.smallest_piece
#print axioms PrefixCredits.two_marginals
#print axioms PrefixCredits.middle_range
