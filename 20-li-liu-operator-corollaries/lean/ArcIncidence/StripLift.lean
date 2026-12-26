module
public import MixedRows

@[expose] public section
namespace ArcIncidence

/-- The first label is the second smallest prime. The other label can be
any of the three larger primes. -/
theorem lift_ranges {w u a b r v W : ℝ}
    (hw : 0 ≤ w) (hu : 0 ≤ u) (small : w+u < 4/45)
    (lo : 2/5-w/2 ≤ a) (hi : a ≤ 2/5+w/3)
    (ord : a ≤ b) (cap : b ≤ 1/2) (orig : 1-u ≤ r) (thin : v ≤ u)
    (dir : W=1+b/2) :
    W-b < r ∧ W+a < 17/10 ∧ W < 2-a ∧ a+b < 1 ∧ 2*a < r ∧
    2*v < a ∧ u+v < a ∧ b > u+v ∧ a < 4/5-w ∧
    (1+1/5+w)/2 < 2/3 ∧ 2/3+W < 2 ∧ 1/5+w+2*u < a := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem shared_label {a b w u n : ℝ}
    (size : n=6/5+w-u) (sep : a < 4/5-w) (loss : u < b) :
    b+2*n+2*a-(2-a-b) < n+2*a+2*b-u ∧
    a+2+n-(2-a-b) < n+2*a+2*b-u := by constructor <;> linarith

/-- A small denominator or a cancelled prime pays the exceptional cost.
The third case uses the complementary polynomial on the unit grid. -/
theorem lifted_cost {a b w u W l h v e q C : ℝ}
    (step : l ≤ h) (top : h ≤ W) (dir : W=1+b/2)
    (slack : 2/3+W < 2) (e₀ : 0 ≤ e) (both : u+v < a) (ord : a ≤ b) (bp : 0 ≤ b)
    (pop : q ≤ max 0 (l+h-2))
    (grid : (l ≤ 2/3 ∧ C ≤ h+2*a-(4/5-w)) ∨
            C ≤ h+2*a-a-(4/5-w) ∨
            C ≤ h+a-(4/5-w)-2*v+(a+v-u+e)) :
    q+C ≤ b+h+2*a-(4/5-w)-v-u+e := by
  rcases grid with ⟨hl,hc⟩|hc|hc <;> rcases le_max_iff.mp pop with hq|hq <;> linarith

theorem asymmetric_grid {a b W w h u v e q C : ℝ}
    (dir : W=1+b/2) (top : h ≤ W)
    (low : 2*a+2*b-u ≤ q+C+max 0 (a+2*b-h))
    (up : q+C ≤ b+h+2*a-(4/5-w)-v-u+e) :
    v ≤ w+e-(b-2/5)/2 ∨ v ≤ w+e+(a-2/5)+(b-2/5) := by
  rcases le_total 0 (a+2*b-h) with hh|hh
  · rw [max_eq_right hh] at low
    right; linarith
  · rw [max_eq_left hh] at low
    left; linarith

theorem retained_graph {a w u v e p X L H z : ℝ}
    (pn : 0 ≤ p) (xn : 0 ≤ X)
    (loss : L ≤ max 0 (w-2*v-e+2*(a-2/5)-p))
    (cost : H=2*(u-e)+2*v-3*p-X+L)
    (paths : z ≤ 6/5+w-2*u+e+2*p+X+2*H) :
    (H+p/2+X/4 ≤ 2*u+2*v-2*e ∧ z ≤ 6/5+w+2*u+4*v-3*e) ∨
    (H+p/2+X/4 ≤ 2*u+w+2*(a-2/5)-3*e ∧
       z ≤ 6/5+3*w+2*u+4*(a-2/5)-5*e) := by
  rcases le_max_iff.mp loss with hl|hl
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem target_projection {G V D a H g P c z n q R E p X : ℝ}
    (edges : c+4*a-H ≤ G+V+D)
    (deg : 2*a-H ≤ D) (vert : V ≤ c+2*p+X)
    (mult : z ≤ V+4*a-2*D)
    (family : G+V+2*D ≤ q+R-g+P+n+2*(4*a-R)-(4*a-z))
    (diff : q+n ≤ R+E) (price : P=2*a-g/2) :
    0 ≤ E-3*g/2+4*(H+p/2+X/4) := by linarith

theorem old_row_cost :
    (358:ℝ)/515+182/515 ≤ 778/515-396/515+206/515-48/515 ∧
    2*((358:ℝ)/515+182/515) ≤ 540/515+max (540/515) (716/515) ∧
    (24:ℝ)/515 > 16/515 ∧ (662:ℝ)/515+358/515 = 2-10/515 := by
  norm_num

#print axioms lift_ranges
#print axioms shared_label
#print axioms lifted_cost
#print axioms asymmetric_grid
#print axioms retained_graph
#print axioms target_projection
#print axioms old_row_cost
end ArcIncidence
