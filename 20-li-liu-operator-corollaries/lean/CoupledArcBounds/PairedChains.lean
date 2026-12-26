module
public import WindowNormals

@[expose] public section
namespace CoupledArcBounds

theorem anchor_degrees {z s ρ : ℝ} (charge : z+s ≤ 6)
    (used : 2-z ≤ ρ) : s-ρ ≤ 4 := by linarith

theorem initial_expansion {S B : ℝ} (pos : 0 < S) (gap : 7*S < B) :
    B-4*S > 2*S ∧ B-4*S < B-3*S ∧ B-7*S > 0 := by
  constructor
  · linarith
  constructor <;> linarith

theorem successive_blocks {H K S B : ℝ}
    (s : S>0) (gap : K ≤ H+B-7*S) :
    K+2*S-H-B < -4*S := by linarith

theorem overlap_precision {H G S : ℝ}
    (large : H-S ≤ G) : max S (G+2*S-H)-G ≤ 2*S-H := by
  have : S ≤ G+2*S-H := by linarith
  rw [max_eq_right this]
  linarith

theorem cross_separation {H D d k S : ℝ} (step : H+10*S < D)
    (left : d ≤ 5*S) (right : k ≤ 5*S) : H-D < -d-k := by linarith

theorem integer_near_zero {n : ℤ} (hl : -1 < n) (hr : n < 1) : n=0 := by omega

theorem short_branch {D m δ : ℝ} (large : 68 < D)
    (atLeft : 121*D ≤ 250*m) (atRight : 2*m ≤ D+6)
    (small : 2*δ < D-68) :
    let H := min m (D-40-δ)
    let E := 8+m-H
    28 < D-m ∧ 20 < m ∧ 8 < H ∧
    30 < 3*m-D ∧ E+14 < D-m ∧ E+14 < m ∧ E+32 < D := by
  dsimp
  rcases min_choice m (D-40-δ) with hm|hm <;>
    rw [hm] <;> repeat' first | constructor | linarith

theorem long_branch {D m : ℝ} (large : 68 < D)
    (cut : D+6 < 2*m) (stop : 10*m ≤ 9*D) :
    6 < 2*m-D ∧ 2 < D-m ∧ 8+max 0 (D-D-0+0+4-2) < D := by
  norm_num
  constructor
  · linarith
  constructor <;> linarith

theorem sharp_contact {D m : ℝ}
    (switch : 2*m=D+6) :
    D-m-(8+m-(D-40)+14) = D-68 := by linarith

theorem two_flat_budget {d D M : ℝ} (large : 68 < D)
    (front : 5*d ≤ D) (long : 10*M ≥ 9*D) (nonneg : 0 ≤ d) :
    d+9 < D/2-3 ∧ (D-d-D/2)/2 > 6 ∧ M+d/2-D+D/4 > 0 ∧ D/2 > 9 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem one_flat_budget {d D : ℝ} (large : 68 < D)
    (small : 125*d ≤ 121*D) : d+2 < D := by linarith

#print axioms anchor_degrees
#print axioms initial_expansion
#print axioms successive_blocks
#print axioms overlap_precision
#print axioms cross_separation
#print axioms integer_near_zero
#print axioms short_branch
#print axioms long_branch
#print axioms sharp_contact
#print axioms two_flat_budget
#print axioms one_flat_budget

end CoupledArcBounds
