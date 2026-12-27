module
public import CongruentNumbersAndThetaLifting.CongruentInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

open WeierstrassCurve.Affine

structure PositiveBranch (t d : ℚ) where
  x : ℚ
  y : ℚ
  hx : 0 < x
  hy : 0 < y
  eqn : OnCubic t d x y

variable {t d x y : ℚ}

theorem root_form : OnCubic t d x y ↔ y^2 = x*(x+t+d)*(x-t+d) := by
  unfold OnCubic
  ring_nf

theorem affine_eq : (curve t d).Equation x y ↔ OnCubic t d x y := by
  rw [equation_iff]
  unfold curve OnCubic
  dsimp
  ring_nf

theorem regular (h : OnCubic t d x y) (hy : y ≠ 0) :
    (curve t d).Nonsingular x y := by
  rw [nonsingular_iff]
  refine ⟨affine_eq.mpr h, Or.inr ?_⟩
  simp [curve]
  intro he; apply hy; linarith

theorem nonzero_x (h : OnCubic t d x y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl
  simp [OnCubic] at h
  contradiction

theorem proper_area (hd : |d| < t) : 0 < t^2 - d^2 := by
  nlinarith [abs_lt.mp hd, mul_pos (sub_pos.mpr (abs_lt.mp hd).2)
    (show 0 < t+d by linarith [(abs_lt.mp hd).1])]

def forwardX (T : Triangle t d) : ℚ := T.a*(T.a+T.c)/2-d

theorem forward_identity (T : Triangle t d) :
    (forwardX T)^2 + 2*d*forwardX T - (t^2-d^2) = T.a^2*forwardX T := by
  unfold forwardX
  linear_combination -T.a^2/4 * T.cosine + (T.a*T.b+2*t)/4 * T.area

theorem forward_pos (hd : |d| < t) (T : Triangle t d) : 0 < forwardX T := by
  have ht := (abs_lt.mp hd).2
  have h : T.b < T.a + T.c := by
    by_contra! e
    nlinarith [T.cosine, T.area, mul_le_mul_of_nonneg_right e T.ha.le,
      sq_nonneg (T.b-T.a-T.c), mul_nonneg (sub_nonneg.mpr e) T.hc.le]
  unfold forwardX
  nlinarith [T.area, mul_lt_mul_of_pos_left h T.ha]

def toBranch (hd : |d| < t) (T : Triangle t d) : PositiveBranch t d :=
  ⟨forwardX T, T.a*forwardX T, forward_pos hd T, mul_pos T.ha (forward_pos hd T), by
    unfold OnCubic
    rw [forward_identity]
    ring⟩

theorem side_identity (h : OnCubic t d x y) (hy : y ≠ 0) :
    y/x = (x^2+2*d*x-(t^2-d^2))/y := by
  have hx := nonzero_x h hy
  rw [div_eq_div_iff hx hy, ← sq, mul_comm _ x]
  exact h

theorem reverse_cosine (h : OnCubic t d x y) (hy : y ≠ 0) :
    (y/x)^2 + (2*t*x/y)^2 - 4*d = ((x^2+(t^2-d^2))/y)^2 := by
  rw [side_identity h hy]
  unfold OnCubic at h
  field_simp
  linear_combination -4*d*h

def fromBranch (hd : |d| < t) (P : PositiveBranch t d) : Triangle t d :=
  ⟨P.y/P.x, 2*t*P.x/P.y, (P.x^2+(t^2-d^2))/P.y,
    div_pos P.hy P.hx, div_pos (mul_pos (mul_pos (by norm_num)
      ((abs_nonneg _).trans_lt hd)) P.hx) P.hy,
    div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (proper_area hd)) P.hy,
    by have := P.hx; have := P.hy; field_simp, reverse_cosine P.eqn P.hy.ne'⟩

def fromPoint (hd : |d| < t) (h : OnCubic t d x y) (hy : y ≠ 0) : Triangle t d :=
  ⟨|y/x|, |2*t*x/y|, |(x^2+(t^2-d^2))/y|,
    abs_pos.mpr (div_ne_zero hy (nonzero_x h hy)),
    abs_pos.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      ((abs_nonneg _).trans_lt hd).ne') (nonzero_x h hy)) hy),
    abs_pos.mpr (div_ne_zero (add_pos_of_nonneg_of_pos (sq_nonneg _) (proper_area hd)).ne' hy),
    by
      have hx := nonzero_x h hy
      have ht := (abs_nonneg _).trans_lt hd
      rw [← abs_mul, show y/x*(2*t*x/y) = 2*t by field_simp, abs_of_pos (by positivity)]
    , by simpa only [sq_abs] using reverse_cosine h hy⟩

theorem branch_left (hd : |d| < t) (T : Triangle t d) :
    fromBranch hd (toBranch hd T) = T := by
  have hx := forward_pos hd T
  have ha := T.ha
  have h₁ : T.a * forwardX T / forwardX T = T.a := by field_simp
  have h₂ : 2*t * forwardX T / (T.a * forwardX T) = T.b := by
    rw [← T.area]; field_simp
  have h₃ : ((forwardX T)^2 + (t^2-d^2)) / (T.a*forwardX T) = T.c := by
    rw [div_eq_iff (by positivity)]
    have f := forward_identity T
    unfold forwardX at *
    linear_combination -f
  simp only [fromBranch, toBranch, h₁, h₂, h₃]

theorem branch_right (hd : |d| < t) (P : PositiveBranch t d) :
    toBranch hd (fromBranch hd P) = P := by
  have hx := P.hx
  have hy := P.hy
  have e := P.eqn
  unfold OnCubic at e
  have f : forwardX (fromBranch hd P) = P.x := by
    simp only [forwardX, fromBranch]
    field_simp
    linear_combination e
  have g : P.y / P.x * P.x = P.y := by field_simp
  simp only [toBranch, f]
  simp only [fromBranch, g]

def triangleEquiv (hd : |d| < t) : Triangle t d ≃ PositiveBranch t d :=
  ⟨toBranch hd, fromBranch hd, branch_left hd, branch_right hd⟩

theorem forward_formula (hd : |d| < t) (T : Triangle t d) :
    (toBranch hd T).x = t*(T.a+T.c)/T.b-d ∧
    (toBranch hd T).y = 2*t*(t*(T.a+T.c)/T.b-d)/T.b := by
  have hb := T.hb
  have eq : T.a = 2*t/T.b := (eq_div_iff hb.ne').mpr T.area
  simp only [toBranch, forwardX]
  rw [eq]
  constructor <;> field_simp

theorem exists_iff_affine (hd : |d| < t) :
    Nonempty (Triangle t d) ↔ ∃ x y, OnCubic t d x y ∧ y ≠ 0 := by
  constructor
  · rintro ⟨T⟩
    exact ⟨_, _, (toBranch hd T).eqn, (toBranch hd T).hy.ne'⟩
  · rintro ⟨x,y,h,hy⟩
    exact ⟨fromPoint hd h hy⟩

theorem same_triangle_signs (hd : |d| < t) (h : OnCubic t d x y) (hy : y ≠ 0) :
    ∃ h' : OnCubic t d x (-y), y ≠ -y ∧
      fromPoint hd h hy = fromPoint hd h' (neg_ne_zero.mpr hy) := by
  refine ⟨by simpa [OnCubic] using h, by intro he; apply hy; linarith, ?_⟩
  simp [fromPoint, abs_div]

theorem doubling_x (h : (curve t d).Nonsingular x y) (hy : y ≠ 0) :
    (Point.some x y h + Point.some x y h).xRep 0 = ((x^2+(t^2-d^2))/y)^2/4 := by
  have e := affine_eq.mp h.1
  unfold OnCubic at e
  have hn : y ≠ (curve t d).negY x y := by simp [negY, curve]; intro he; apply hy; linarith
  rw [Point.xRep_add_self_of_Y_ne h hn]
  change _ / (4*x^3 + (curve t d).b₂*x^2 + 2*(curve t d).b₄*x +
    (curve t d).b₆) = _
  have f : 4*x^3 + (curve t d).b₂*x^2 + 2*(curve t d).b₄*x +
      (curve t d).b₆ = 4*y^2 := by
    simp only [curve, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    linear_combination -4*e
  rw [f]
  simp only [curve, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  field_simp
  ring

#print axioms root_form
#print axioms affine_eq
#print axioms regular
#print axioms nonzero_x
#print axioms proper_area
#print axioms forward_identity
#print axioms forward_pos
#print axioms side_identity
#print axioms reverse_cosine
#print axioms branch_left
#print axioms branch_right
#print axioms forward_formula
#print axioms exists_iff_affine
#print axioms same_triangle_signs
#print axioms doubling_x

end CongruentNumbersAndThetaLifting
