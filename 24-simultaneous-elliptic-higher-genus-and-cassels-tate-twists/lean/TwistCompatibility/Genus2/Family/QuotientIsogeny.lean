import Mathlib

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH.Quotient

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def quintic (d h x : L) := 2*d*x*(x^2-1)*(x^2-h^2)
def u (x h : L) := x + h/x
def v (x y b : L) := y*(x+b)/x^2
def cubic (d h b t : L) := 2*d*(t+2*b)*(t^2-(h+1)^2)
def slope (x h : L) := 1 - h/x^2

theorem centered (d x : L) :
    2*d*x*(x-120)*(x-121)*(x-122)*(x-242) = quintic d (11^2) (x-121) := by
  unfold quintic
  ring

theorem involution {x b : L} (y : L) (hx : x ≠ 0) (hb : b ≠ 0) :
    u (b^2/x) (b^2) = u x (b^2) ∧
    v (b^2/x) (b^3*y/x^3) b = v x y b ∧
    v (b^2/x) (b^3*y/x^3) (-b) = -v x y (-b) := by
  unfold u v
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

theorem equation {x y d h b : L} (hx : x ≠ 0) (hb : b^2 = h)
    (hy : y^2 = quintic d h x) :
    (v x y b)^2 = cubic d h b (u x h) := by
  subst h
  rw [v,div_pow,mul_pow,hy]
  unfold quintic cubic u
  field_simp
  ring

theorem both_equations {x y d h b : L} (hx : x ≠ 0) (hb : b^2 = h)
    (hy : y^2 = quintic d h x) :
    (v x y b)^2 = 2*d*(u x h + 2*b)*((u x h)^2-(h+1)^2) ∧
    (v x y (-b))^2 = 2*d*(u x h - 2*b)*((u x h)^2-(h+1)^2) := by
  refine ⟨equation hx hb hy,?_⟩
  simpa only [cubic,mul_neg,sub_eq_add_neg] using
    equation hx (show (-b)^2 = h by rw [neg_sq,hb]) hy

theorem simple_roots {b : K} (hc : (2 : K) ≠ 0) (h₁ : b^2 ≠ 1) (h₂ : b^2 ≠ -1) :
    b^2 + 1 ≠ -(b^2 + 1) ∧ -2*b ≠ b^2+1 ∧ -2*b ≠ -(b^2+1) := by
  constructor
  · intro he
    have hh : b^2 + 1 ≠ 0 := fun h => h₂ (eq_neg_of_add_eq_zero_left h)
    exact mul_ne_zero hc hh (by linear_combination he)
  constructor
  · intro he
    have hz : (b+1)^2 = 0 := by linear_combination -he
    have hb := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hz)
    exact h₁ (by rw [hb];ring)
  · intro he
    have hz : (b-1)^2 = 0 := by linear_combination he
    exact h₁ (by rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hz)];ring)

theorem derivative (D : Derivation K L L) (x : L) (h : K) (dx : D x = 1) :
    D (u x (algebraMap K L h)) = slope x (algebraMap K L h) := by
  rw [u,map_add,D.leibniz_div,D.map_algebraMap,dx,slope]
  simp only [smul_eq_mul,div_eq_mul_inv,inv_pow]
  ring

theorem differential {x y h b : L} (hx : x ≠ 0) (hy : y ≠ 0)
    (hb : b^2 = h) (hp : x + b ≠ 0) :
    slope x h / v x y b = (x-b)/y := by
  subst h
  unfold slope v
  field_simp
  ring

theorem nonconstant {x : L} (hx : Transcendental K x) (b : K) :
    x ≠ algebraMap K L b := fun he => hx (he.symm ▸ isAlgebraic_algebraMap b)

theorem independent {x : L} {b : K} (hc : (2 : K) ≠ 0)
    (hx : Transcendental K x) (hb : b ≠ 0) :
    LinearIndependent K ![x - algebraMap K L b, x + algebraMap K L b] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hr : algebraMap K L (s+t) * x = algebraMap K L ((s-t)*b) := by
    simp only [Algebra.smul_def] at h
    rw [map_add,map_mul,map_sub]
    linear_combination h
  have hz : s+t = 0 := by
    by_contra hn
    apply nonconstant hx ((s-t)*b/(s+t))
    have hne : algebraMap K L (s+t) ≠ 0 := by rwa [Ne,map_eq_zero]
    rw [map_div₀,eq_div_iff hne,mul_comm,hr]
  rw [hz,map_zero,zero_mul,eq_comm,map_eq_zero] at hr
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right hb)
  subst t
  have hs : s = 0 := (mul_eq_zero.mp (show 2*s = 0 by rw [two_mul,hz])).resolve_left hc
  exact ⟨hs,hs⟩

theorem rational_independent {b : K} (hc : (2 : K) ≠ 0) (hb : b ≠ 0) :
    LinearIndependent K
      ![RatFunc.X - algebraMap K (RatFunc K) b, RatFunc.X + algebraMap K (RatFunc K) b] :=
  independent hc RatFunc.transcendental_X hb

theorem pullbacks {x y : L} {b h : K} (dx : Transcendental K x)
    (hy : y ≠ 0) (hb : b^2 = h) (D : Derivation K L L) (hd : D x = 1) :
    let B := algebraMap K L b
    let du := D (u x (algebraMap K L h))
    du / v x y B = (x-B)/y ∧ du / v x y (-B) = (x+B)/y := by
  have hp : x + algebraMap K L b ≠ 0 := by
    intro he
    exact nonconstant dx (-b) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left he)
  have hn : x + -algebraMap K L b ≠ 0 := by
    rw [← sub_eq_add_neg]
    exact sub_ne_zero.mpr (nonconstant dx b)
  have hs : (algebraMap K L b)^2 = algebraMap K L h := by rw [← map_pow,hb]
  dsimp only
  rw [derivative D x h hd]
  exact ⟨differential dx.ne_zero hy hs hp, by
    simpa only [sub_neg_eq_add] using differential dx.ne_zero hy ((neg_sq _).trans hs) hn⟩

/- The matrix on regular differential coefficients is invertible. -/
set_option maxHeartbeats 900000 in
theorem isogeny_criterion {x y : L} {b h : K} (hc : (2 : K) ≠ 0)
    (dx : Transcendental K x) (hy : y ≠ 0) (hb : b^2 = h) (hn : b ≠ 0)
    (D : Derivation K L L) (hd : D x = 1) :
    let B := algebraMap K L b
    let du := D (u x (algebraMap K L h))
    LinearIndependent K ![du / v x y B, du / v x y (-B)] ∧
    IsUnit (!![-b,b;1,1] : Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨ha,hs⟩ := pullbacks dx hy hb D hd
  dsimp only
  rw [ha,hs,LinearIndependent.pair_iff,Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro s t he
    have hi := independent (x := x) (b := b) hc dx hn
    rw [LinearIndependent.pair_iff] at hi
    apply hi s t
    simp only [Algebra.smul_def,mul_div_assoc',← add_div] at he
    simpa only [Algebra.smul_def] using (div_eq_zero_iff.mp he).resolve_right hy
  · rw [Matrix.det_fin_two,isUnit_iff_ne_zero]
    change -b * 1 - b * 1 ≠ 0
    rw [mul_one,mul_one,show -b-b = -(2*b) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero hc hn)

end TwistCompatibility.Genus2.Curves.CurveH.Quotient
