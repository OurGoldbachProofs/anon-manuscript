module
public import DilationCore

@[expose] public section
namespace ArcIncidence

/-- One label family indexes the graphs. The other indexes their edges. -/
theorem two_cs {n a b U v u E e p l X L T F P R : ℝ}
    (steps : n+a+b-U-v ≤ T)
    (cs₁ : 2*T ≤ P + (b-l) + (n+u-2*U-E))
    (four : F ≤ n+u-2*v-e + 2*a-p-X+L)
    (cs₂ : 2*P ≤ R + F) :
    n-u+E+2*a+2*b-(2*u+2*v-E-e-p-2*l-X+L) ≤ R := by linarith

theorem diagonals {a b v u E e p l ξ L H : ℝ}
    (En : 0 ≤ E) (ln : 0 ≤ l) (lv : l ≤ v)
    (cost : H = 2*u+2*v-E-e-p-2*l-ξ+L)
    (one : u+v < a) (two : H+v < b) :
    0 < a-u+E-v+l ∧ v < b-2*u+E+e+p+l+ξ-L ∧ b+v < 2*b-H := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem graph_families {G V D a b c H ξ p z : ℝ}
    (verts : G+V ≤ c+2*a) (one : V ≤ c+2*p+ξ)
    (edges : c+2*a+2*b-H ≤ G+V+D) (paths : z ≤ V+4*b-2*D) :
    2*b-H ≤ D ∧ z ≤ c+2*p+ξ+2*H := by constructor <;> linarith

theorem two_envelopes {Y a b h H u v ρ E e p l ξ L z : ℝ}
    (p₀ : 0 ≤ p) (l₀ : 0 ≤ l) (x₀ : 0 ≤ ξ) (E₀ : 0 ≤ E) (e₀ : 0 ≤ e)
    (v₁ : v ≤ ρ) (loss : L ≤ max 0 (h-u-2*v-e+a-p-Y+b))
    (cost : H = 2*u+2*v-E-e-p-2*l-ξ+L)
    (paths : z ≤ h-3*u+E+2*p+ξ+2*H) :
    (H ≤ 2*u+2*ρ ∧ z ≤ h+u+4*ρ) ∨
    (H ≤ u+h+a+b-Y ∧ z ≤ 3*h-u+2*a+2*b-2*Y) := by
  rcases le_max_iff.mp loss with hm|hm
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem optimize_floor {z W R H g b : ℝ} (floor : R = max W ((z+2*W)/3))
    (short : z < W+b)
    (small : 2*H < g) (mid : 2*H+2*(z-W)/3 < g) :
    W ≤ R ∧ z-R < b ∧ 2*H+max 0 (2*R-2*W) < g ∧ 2*H+z-R < g := by
  have lo : W ≤ R := by rw [floor]; exact le_max_left _ _
  refine ⟨lo, by linarith, ?_, ?_⟩
  · rw [max_eq_right (show (0:ℝ) ≤ 2*R-2*W by linarith)]
    rcases le_max_iff.mp floor.le with h|h <;> linarith
  · have hi : (z+2*W)/3 ≤ R := by rw [floor]; exact le_max_right _ _
    linarith

/-- The graph lift inherits the coarse grid lower bound on the shortest vector. -/
theorem short_vector {r t g x d w : ℝ} (height : r-t ≤ w)
    (grid : d ≤ w+t+x-1) (cost : g=1-x+d-t) : max g (r-t) ≤ w := by
  exact max_le (by linarith) height

theorem rotation {H z g b W R w : ℝ} (low : R ≤ w) (high : w ≤ z)
    (one : 2*H+z-R < g) (two : 2*H+4*z-4*W-2*b < g) :
    2*H-g+z-w+2*max 0 (2*w-2*W-b) < 0 := by
  rcases le_total 0 (2*w-2*W-b) with h|h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

theorem path_budget {D H z g b W w n : ℝ}
    (deg : 2*b-H ≤ D) (grid : n ≤ w-g)
    (cs : 2*D ≤ 2*max 0 (2*w-2*W-b)+n+2*(4*b-w)-(4*b-z)) :
    0 ≤ 2*H-g+z-w+2*max 0 (2*w-2*W-b) := by linarith

#print axioms two_cs
#print axioms diagonals
#print axioms graph_families
#print axioms two_envelopes
#print axioms optimize_floor
#print axioms short_vector
#print axioms rotation
#print axioms path_budget
end ArcIncidence
