import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RankThresholds

def stratum (r x u k : ℝ) : Prop :=
  4*r - 1 - x ≤ k ∧ 0 ≤ k ∧
    (k ≤ 6*r - 2 ∨ 2*r + k ≤ 2*(x+u) ∨ 2*r - x ≤ x+u ∨ 1 ≤ 3*x+u)

theorem full_circle {r x u k a : ℝ} (h : stratum r x u k)
    (hu : 0 ≤ u) (hr : a ≤ r) (hb : 2*r ≤ 1-a)
    : a ≤ x+u := by
  obtain ⟨hc, hk, h1 | h2 | h3 | h4⟩ := h <;> linarith

theorem above_level {r x u k s t a : ℝ} (h : stratum r x u k)
    (ha : a ≤ r) (hx : x ≤ t) (hb : 2*r < 1-t)
    (h1 : 2*s ≤ 6*a-1-t) :
    s ≤ x+u := by
  obtain ⟨hc, hk, h4 | h5 | h6 | h7⟩ := h <;> linarith

theorem high_window {r x u k η : ℝ} (h : stratum r x u k)
    (hl : 67/202+η ≤ r) (hr : r ≤ 76/202-η)
    (he : 0 < η) (hx : x ≤ 25/101+η) : 75/202 ≤ x+u := by
  apply above_level h hl hx <;> linarith

theorem cost_balance (a b : ℝ) :
    ((5-(3*a+b-1))/4 - 17/32 = 3/4 - (1-2*b)/2) ↔
    (3*a+5*b = 23/8) := by
  constructor <;> intro h <;> linarith

theorem both_costs {η : ℝ} (hp : 0 < η) :
    max (max (19/32) (5/8))
      (max (2*(139/202-η/4)-3/4) ((5-75/202)/4-17/32)) < 253/404 := by
  simp only [max_lt_iff]
  exact ⟨⟨by norm_num, by norm_num⟩, by linarith, by norm_num⟩

theorem carry_two {b t v w z : ℝ}
    (ht : t < 3*b/2) (hs : v+w+z ≤ t)
    (h1 : b ≤ v+w) (h2 : b ≤ v+z) (h3 : b ≤ w+z) : False := by
  linarith

end RankThresholds

#print axioms RankThresholds.full_circle
#print axioms RankThresholds.above_level
#print axioms RankThresholds.high_window
#print axioms RankThresholds.cost_balance
#print axioms RankThresholds.both_costs
#print axioms RankThresholds.carry_two
