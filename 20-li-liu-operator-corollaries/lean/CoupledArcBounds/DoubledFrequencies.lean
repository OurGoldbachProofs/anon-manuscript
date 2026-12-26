module
public import RayDirections

@[expose] public section
namespace CoupledArcBounds

theorem projected_relation (u v a b p q h k : ℝ) :
    p*(a*u-b*v)-(a*h-b*k) = a*(p*u-h)-b*(p*v-k) ∧
    q*(a*u-b*v)-(a*h-b*k) = a*(q*u-h)-b*(q*v-k) := by
  constructor <;> ring

theorem three_factor_loss {a b g u v e w : ℝ}
    (ineq : 2*a+2*b-u ≤ b+w+2*a-g-v-u+e+max (a+2*b-w) 0) :
    v ≤ e+max (w-b-g) (a+b-g) := by
  rcases max_choice (a+2*b-w) 0 with h|h <;> rw [h] at ineq
  · linarith [le_max_right (w-b-g) (a+b-g)]
  · linarith [le_max_left (w-b-g) (a+b-g)]

theorem first_cut {u v e E p l ξ ρ T : ℝ}
    (pe : 0 ≤ E) (pl : 0 ≤ l) (px : 0 ≤ ξ)
    (ne : 0 ≤ e) (budget : v ≤ ρ) (saved : v ≤ e+T) :
    2*u+2*v-E-e-p-2*l-ξ+p+ξ/2+E/2 ≤ 2*u+ρ+min ρ T := by
  rcases min_choice ρ T with h|h <;> rw [h] <;> linarith

theorem rank_tightness {h Y u a b E e p l ξ z ε : ℝ}
    (normalization : 3*h-3*Y= -2+3*ε)
    (cap : z ≤ h-3*u+E+2*p+ξ+2*(u+h+a+b-Y-E-2*e-2*p-2*l-ξ))
    (rank : Y+a-2*b ≤ z) :
    u+E+4*e+2*p+4*l+ξ+(2-a-4*b) ≤ 3*ε := by linarith

theorem retained_edges {G N c a b v total : ℝ}
    (vertices : G+N ≤ c+2*a)
    (common : c+2*a+b-2*v ≤ G+total) :
    N+b-2*v ≤ total := by linarith

theorem image_cost {G N c n a u p ξ v L M : ℝ}
    (graph : c+2*a-2*v ≤ G+N)
    (vertices : N ≤ c+2*p+ξ)
    (images : G+M ≤ n+u+2*a-p-ξ+L) :
    M ≤ n+u+L+p+2*v := by linarith

theorem second_graph {N S E p ξ V H z : ℝ}
    (pe : 0 ≤ E) (pp : 0 ≤ p) (px : 0 ≤ ξ)
    (bound : H ≤ 2*S+2*V-2*E-3*p-ξ)
    (size : z ≤ N-S+E+2*p+ξ+2*H) :
    H ≤ 2*S+2*V ∧ z ≤ N+3*S+4*V := by constructor <;> linarith

theorem twice_equal (t : ℝ) :
    let b : ℝ := 2/5
    let H := 2*b-2/3
    let z := 4/3-t+3*H
    let A := 2-t+2*b
    A-2*b-z = 4/15 ∧ 2/3-4*H-4*z+2*A+2*b = 2*t-2/5 := by
  dsimp
  constructor <;> ring

theorem excess_of_raw_volume (t : ℝ) :
    let a : ℝ := 4/5
    2*(2-a)+(3*a-2+t)-(t+3-1/3)=2/15 := by dsimp; ring

#print axioms projected_relation
#print axioms three_factor_loss
#print axioms first_cut
#print axioms rank_tightness
#print axioms retained_edges
#print axioms image_cost
#print axioms second_graph
#print axioms twice_equal
#print axioms excess_of_raw_volume

end CoupledArcBounds
