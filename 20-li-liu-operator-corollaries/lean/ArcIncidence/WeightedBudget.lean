module
public import StripLift

@[expose] public section
namespace ArcIncidence

structure StripData (w u a b e v η T H z : ℝ) : Prop where
  positive : 0 ≤ w
  mass : 0 ≤ u
  band : w+u < T
  power : 0 ≤ η
  right : η ≤ 1/20
  first : (T ≤ 4/45-22*η/9 ∨ (T ≤ 32/415 ∧ 745*T ≤ 64-160*η))
  lower : 2/5-w/2 ≤ a
  order : a ≤ b
  upper : b ≤ 2/5+w/3
  cap : b ≤ 2/5+2*η
  sum : -4*η ≤ 2*(a-2/5)+(b-2/5)
  deficit : 0 ≤ e
  thin : v ≤ u
  lift : v ≤ w+e-(b-2/5)/2 ∨ v ≤ w+e+(a-2/5)+(b-2/5)
  envelope : (H ≤ 2*u+2*v-2*e ∧ z ≤ 6/5+w+2*u+4*v-3*e) ∨
    (H ≤ 2*u+w+2*(a-2/5)-3*e ∧ z ≤ 6/5+3*w+2*u+4*(a-2/5)-5*e)

set_option maxHeartbeats 4000000 in
theorem strip_paths {w u a b e v η T H z r : ℝ}
    (data : StripData w u a b e v η T H z) (hr : 1-u ≤ r) :
    H+u < a ∧ z < 2-a ∧ z < 4*a ∧ z < 6/5+a ∧ z < 17/10 ∧
    2*H+2*z-2-a < 4/5-w+a ∧ 2*H+z-r < 4/5-w+a ∧
    2*H < 4/5-w ∧ 2*H+2/5-a < 4/5-w ∧
    2*H+z-6/5 < 4/5-w ∧ 2*H+4*z-4-4*a < 4/5-w+a-v := by
  obtain ⟨_,_,_,_,_,first,_,_,_,_,_,_,_,lift,env⟩ := data
  rcases first with t|⟨_,_⟩ <;> rcases env with ⟨_,_⟩|⟨_,_⟩ <;> rcases lift with l|l <;>
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 2200000 in
theorem strip_budget {w u a b e v η T H z E m : ℝ}
    (data : StripData w u a b e v η T H z)
    (price : E ≤ 2/5+2*η-2*u) (size : 6/5-T+2*η < m) :
    2*H+4*z-4-4*a < m-E ∧ 2*H+z-6/5 < m-E ∧ E-3*(4/5-w)/2+4*H < 0 := by
  obtain ⟨_,_,_,_,_,first,_,_,_,_,_,_,_,lift,env⟩ := data
  rcases first with t|⟨_,_⟩ <;> rcases env with ⟨_,_⟩|⟨_,_⟩ <;> rcases lift with l|l <;>
    refine ⟨?_,?_,?_⟩ <;> linarith

theorem diagonal_test {H a z m E n w D : ℝ}
    (deg : 2*a-H ≤ D) (low : 6/5 ≤ w) (high : w ≤ z)
    (cs : 2*D ≤ 2*max 0 (2*w-2-2*a)+n+2*(4*a-w)-(4*a-z))
    (diag : n ≤ w+E-m) :
    m-E ≤ 2*H+4*z-4-4*a ∨ m-E ≤ 2*H+z-6/5 := by
  rcases le_total 0 (2*w-2-2*a) with hm|hm
  · rw [max_eq_right hm] at cs; left; linarith
  · rw [max_eq_left hm] at cs; right; linarith

theorem tight_diag {T d w u : ℝ} (p : w=T/2-d) (q : u=T/2+d)
    (eq : 18*T+22*d=8/5) :
    2*(4*u)+4*(6/5+w+6*u)-4-4*(2/5+d) = 4/5-T+2*u := by linarith

theorem tight_diff {T η : ℝ} (eq : 745*T=64-160*η) :
    2/5+2*η-2*(5*T/8)-3*(4/5-3*T/8)/2+4*(4*(5*T/8)) = 0 := by linarith

theorem breakpoints :
    (4:ℝ)/45-22*(2/415)/9=32/415 ∧
    (64:ℝ)-160*(17/415)=745*(32/415) ∧
    (1:ℝ)/5+2/5-(4/45)/2=5/9 ∧
    (289:ℝ)/515-5/9=26/4635 ∧
    (5:ℝ)/9-8/15=1/45 ∧ (56:ℝ)/745 > 56/845 := by norm_num

#print axioms strip_paths
#print axioms strip_budget
#print axioms diagonal_test
#print axioms tight_diag
#print axioms tight_diff
#print axioms breakpoints
end ArcIncidence
