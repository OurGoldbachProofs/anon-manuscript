module
public import WindowNormals

@[expose] public section
namespace CoupledArcBounds

theorem walk_cover {m D j : ℝ} (lo : 54*D ≤ 100*(j*m))
    (hi : 100*((j-1)*m) ≤ 54*D) (small : 100*m < 43*D) :
    54*D ≤ 100*(j*m) ∧ 100*(j*m) < 97*D := by
  constructor
  · exact lo
  · linarith

theorem first_cost {D S : ℝ} (cost : 24000*S ≤ 125*D/10) (pos : D>0) :
    5*S < 43*D/100 ∧ 10*S < 3*D/100 := by constructor <;> linarith

theorem scale_ratio {y Δ : ℝ} (defn : Δ=3*y-1)
    (left : 1/3 < y) (right : y ≤ 1/2) :
    0 < Δ ∧ Δ ≤ y ∧ 162*y/25+6*Δ < 125*y/10 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem next_cost {r e S R E : ℝ}
    (cp : S ≤ 2*r) (cr : R ≤ r+4*S) (ce : E ≤ e+2*S) :
    R ≤ 9*r ∧ E ≤ e+4*r := by constructor <;> linarith

theorem terminal_cost {S r e T J E : ℝ}
    (p : r ≤ 36*S) (q : e ≤ 18*S) (t : T ≤ 2*r)
    (j : J ≤ r+3*T) (k : E ≤ e+2*T) :
    J ≤ 252*S ∧ E ≤ 162*S := by constructor <;> linarith

theorem two_returns {D S α J E m L : ℝ}
    (hd : D ≥ 16000) (hs : 24000*S ≤ 125*D/10)
    (hj : J ≤ 252*S) (he : E ≤ 162*S)
    (hl : L ≤ 2*D) (hm : m ≤ α)
    (ha : 100*α ≥ 43*D)
    (hc : 100*m ≥ 43*D ∨ 100*α ≥ 54*D) :
    D-18*S > 10*(72*S) ∧ α > 5*(72*S) ∧
    (4*α > L+J ∨ (4*α+m > L+J+2 ∧ D-m > E+J+2 ∧ D > E+2*J+4)) := by
  constructor
  · linarith
  constructor
  · linarith
  by_cases hm' : 100*m ≥ 43*D
  · by_cases h : 100*m ≥ 60*D
    · left
      linarith
    · right
      refine ⟨?_,?_,?_⟩ <;> linarith
  · left
    rcases hc with h|h <;> linarith

#print axioms walk_cover
#print axioms first_cost
#print axioms scale_ratio
#print axioms next_cost
#print axioms terminal_cost
#print axioms two_returns

end CoupledArcBounds
