module
public import PrimeDilation.Asymmetric
@[expose] public section
namespace PrimeDilation

/-- H is the degree loss, h is its enlargement for the projection budget.
The argument works with any nonnegative losses in the rectangle count. -/
theorem envelope {H h c z u v w a E P R L : ℝ}
    (support : 0 ≤ E) (primes : 0 ≤ P) (relation : 0 ≤ R)
    (deg : H = 2*(u-E)+2*v-3*P-R+L)
    (scale : h = H+P/2+R/4)
    (total : c = 6/5+w-2*u+E)
    (loss : L ≤ max 0 (w+2*(a-2/5)-2*v))
    (paths : z ≤ c+2*P+R+2*H) :
    H ≤ h ∧ ((h ≤ 2*u+2*v ∧ z ≤ 6/5+w+2*u+4*v) ∨
      (h ≤ 2*u+w+2*(a-2/5) ∧ z ≤ 6/5+3*w+2*u+4*(a-2/5))) := by
  refine ⟨by linarith,?_⟩
  rcases le_max_iff.mp loss with hl|hl
  · left; constructor <;> linarith
  · right; constructor <;> linarith

structure Range (u w a v h z : ℝ) : Prop where
  mu : 0 ≤ u
  mw : 0 ≤ w
  cap : w+u < 56/845
  slotLo : 2/5-w/2 ≤ a
  slotHi : a ≤ 2/5+w/3
  sample : v ≤ u
  mixed : v ≤ 5*w/2 ∨ 3*v ≤ 3*w+u+(a-2/5)
  env : (h ≤ 2*u+2*v ∧ z ≤ 6/5+w+2*u+4*v) ∨
    (h ≤ 2*u+w+2*(a-2/5) ∧ z ≤ 6/5+3*w+2*u+4*(a-2/5))

theorem path_margins {u w a v h z : ℝ} (p : Range u w a v h z) :
    h+u < a ∧ z < 2-a ∧ z < 4*a ∧ z-6/5 < a ∧ z < 17/10 := by
  obtain ⟨_,_,_,_,_,_,rank,env⟩ := p
  rcases env with ⟨_,_⟩|⟨_,_⟩ <;> rcases rank with hh|hh <;>
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem remove_pairs {u w a v h z r : ℝ} (p : Range u w a v h z)
    (hr : 1-u ≤ r) :
    2*h+(2*z-2-a) < 4/5-w+a ∧ 2*h+z-r < 4/5-w+a ∧
    2*h+max 0 (2/5-a) < 4/5-w ∧ 2*h+z-6/5 < 4/5-w ∧
    2*h+4*z-4-4*a < 4/5-w+a-v := by
  have hu : 0 ≤ max 0 (2/5-a) := le_max_left _ _
  have hm : max 0 (2/5-a) ≤ w/2 := max_le (by linarith [p.mw]) (by linarith [p.slotLo])
  obtain ⟨_,_,_,_,_,_,rank,env⟩ := p
  rcases env with ⟨_,_⟩|⟨_,_⟩ <;> rcases rank with hh|hh <;>
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem rotation_cases {a H z W X : ℝ} (low : 6/5 ≤ W) (high : W ≤ z)
    (row : X ≤ 2*H+z-W+2*max 0 (2*W-2-2*a)) :
    X ≤ 2*H+z-6/5 ∨ X ≤ 2*H+4*z-4-4*a := by
  rcases le_total 0 (2*W-2-2*a) with hi|hi
  · rw [max_eq_right hi] at row; right; linarith
  · rw [max_eq_left hi] at row; left; linarith

theorem five_group_gap {u w a v h z H W : ℝ} (p : Range u w a v h z)
    (loss : H ≤ h) (low : 6/5 ≤ W) (high : W ≤ z)
    (row : 4/5-w ≤ 2*H+z-W+2*max 0 (2*W-2-2*a)) :
    28/435 ≤ w+u := by
  rcases rotation_cases low high row with h₁|h₂
  · have := (remove_pairs p (le_refl (1-u))).2.2.2.1
    exfalso; linarith
  · obtain ⟨_,_,_,_,_,_,rank,env⟩ := p
    rcases env with ⟨_,_⟩|⟨_,_⟩ <;> rcases rank with hh|hh <;> linarith

theorem diagonal {u w a v h z H W e m β : ℝ} (p : Range u w a v h z)
    (loss : H ≤ h) (low : 6/5 ≤ W) (high : W ≤ z)
    (cost : u+2*e ≤ β) (mass : 124/169+2*β < m) :
    2*H+z-W+2*max 0 (2*W-2-2*a) < m-4*e := by
  by_contra! bad
  rcases rotation_cases low high bad with h₁|h₂
  · obtain ⟨_,_,_,_,_,_,rank,env⟩ := p
    rcases env with ⟨_,_⟩|⟨_,_⟩ <;> rcases rank with hh|hh <;> linarith
  · obtain ⟨_,_,_,_,_,_,rank,env⟩ := p
    rcases env with ⟨_,_⟩|⟨_,_⟩ <;> rcases rank with hh|hh <;> linarith

theorem projected {u w a v h z e β : ℝ} (p : Range u w a v h z)
    (cost : u+2*e ≤ β) (top : β ≤ 1/4) :
    4*e-(4/5-w)+max a (2*a-(4/5-w)/2)-2*a+4*h < 0 := by
  have cap : max a (2*a-(4/5-w)/2) = 2*a-(4/5-w)/2 :=
    max_eq_right (by linarith [p.slotLo])
  rw [cap]
  obtain ⟨_,_,_,_,_,_,rank,env⟩ := p
  rcases env with ⟨_,_⟩|⟨_,_⟩ <;> rcases rank with hh|hh <;> linarith

/-- The two branches of the divisor charge use the same graph family. -/
theorem weighted_contradiction {u w a v h z H W e m β G V D n C c P R : ℝ}
    (p : Range u w a v h z) (loss : H ≤ h) (low : 6/5 ≤ W) (high : W ≤ z)
    (cost : u+2*e ≤ β) (mass : 124/169+2*β < m) (top : β ≤ 1/4)
    (adjust : h = H+P/2+R/4) (degree : 2*a-H ≤ D)
    (vertices : V ≤ c+2*P+R) (edges : c+4*a-H ≤ G+V+D)
    (paths : z ≤ V+4*a-2*D)
    (rot : 2*D ≤ 2*max 0 (2*W-2-2*a)+n+2*(4*a-W)-(4*a-z))
    (sum : G+V+2*D ≤ C+W-(4/5-w)+max a (2*a-(4/5-w)/2)+n+2*(4*a-W)-(4*a-z))
    (residue : C+n+2*m-4*e ≤ W+max (C+m) (2*m)) : False := by
  rcases le_total (C+m) (2*m) with hm|hm
  · rw [max_eq_right hm] at residue
    linarith only [projected p cost top,residue,sum,adjust,degree,vertices,edges,paths]
  · rw [max_eq_left hm] at residue
    linarith only [diagonal p loss low high cost mass, residue, degree, rot]

#print axioms envelope
#print axioms path_margins
#print axioms remove_pairs
#print axioms rotation_cases
#print axioms five_group_gap
#print axioms diagonal
#print axioms projected
#print axioms weighted_contradiction
end PrimeDilation
