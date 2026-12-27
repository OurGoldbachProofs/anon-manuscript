module
public import CubicTwistsAndSumOfTwoCubes.CtcMaps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

open WeierstrassCurve Affine

def ordinate {b : ℚ} : pt b → Option ℚ
  | .zero => none
  | .some _ y _ => some y

lemma ordinate_inj {b : ℚ} : Function.Injective (@ordinate b) := by
  intro P Q
  cases P <;> cases Q <;> simp only [ordinate, Option.some.injEq, Point.some.injEq,
    reduceCtorEq, false_implies, implies_true]
  case some.some x y h z w g =>
    intro e
    subst w
    refine ⟨(show Odd 3 by decide).pow_injective ?_, rfl⟩
    change x^3 = z^3
    linarith [curveEq h, curveEq g]

/-- Eliminate the curve coefficient b using b = y² − x³. -/
def vx (u x y : ℚ) := (4*y^2 - 3*x^3) / (u^2*x^2)
def vy (u x y : ℚ) := y * (9*x^3 - 8*y^2) / (u^3*x^3)

lemma velu_regular {b c u x y : ℚ} (hc : c ≠ 0) (hu : u ≠ 0)
    (hs : u^6*c = -27*b) (h : (cubic b).Nonsingular x y) (hx : x ≠ 0) :
    (cubic c).Nonsingular (vx u x y) (vy u x y) := by
  apply regular hc
  have eq := curveEq h
  unfold vx vy
  field_simp
  grind +ring

def velu {b c u : ℚ} (hc : c ≠ 0) (hu : u ≠ 0) (hs : u^6*c = -27*b) : pt b → pt c
  | .zero => 0
  | .some x _ h => if hx : x = 0 then 0 else .some _ _ (velu_regular hc hu hs h hx)

lemma velu_some {b c u x y : ℚ} (hc : c ≠ 0) (hu : u ≠ 0)
    (hs : u^6*c = -27*b) (h : (cubic b).Nonsingular x y) (hx : x ≠ 0) :
    velu hc hu hs (.some x y h) = .some _ _ (velu_regular hc hu hs h hx) := by
  simp only [velu, dite_eq_right hx]

def dx (x y : ℚ) := (3*x^2 / (2*y))^2 - x - x
def dy (x y : ℚ) := -(3*x^2 / (2*y) * (dx x y - x) + y)

lemma twice {b x y : ℚ} (h : (cubic b).Nonsingular x y) (hy : y ≠ 0) :
    ∃ h' : (cubic b).Nonsingular (dx x y) (dy x y),
      Point.some x y h + Point.some x y h = Point.some _ _ h' := by
  have hy' : y ≠ (cubic b).negY x y := by simp [negY, cubic]; grind
  have sl : (cubic b).slope x x y y = 3*x^2/(2*y) := by
    rw [slope_of_Y_ne rfl hy']
    simp [cubic, negY, two_mul]
  have sx : (cubic b).addX x x ((cubic b).slope x x y y) = dx x y := by
    rw [sl]; simp [addX, cubic, dx]
  have sy : (cubic b).addY x x y ((cubic b).slope x x y y) = dy x y := by
    rw [addY, negAddY, sx, sl]; simp [negY, cubic, dy]
  refine ⟨?_, ?_⟩
  · exact sx ▸ sy ▸ nonsingular_add h h (fun e => hy' e.2)
  · rw [Point.add_self_of_Y_ne hy', Point.some.injEq]
    exact ⟨sx, sy⟩

lemma flex {b x y : ℚ} (h : (cubic b).Nonsingular x y) (hy : y ≠ 0)
    (hf : x * (4*y^2-3*x^3) = 0) : (3 : ℕ) • Point.some x y h = 0 := by
  obtain ⟨h',e⟩ := twice h hy
  have he : dx x y = x := by
    unfold dx
    field_simp
    grind +ring
  rw [show (3 : ℕ) = 1 + 2 from rfl, add_smul, one_smul, two_smul, e]
  apply Point.add_of_Y_eq he.symm
  simp [dy, he, negY, cubic]

lemma secantY {b x y z w : ℚ} (h : (cubic b).Nonsingular x y)
    (g : (cubic b).Nonsingular z w) (hx : x ≠ z) :
    ordinate (Point.some x y h + Point.some z w g) =
      some (-((y-w)/(x-z)*(((y-w)/(x-z))^2-x-z-x) + y)) := by
  rw [Point.add_of_X_ne hx]
  change some ((cubic b).addY x z y ((cubic b).slope x z y w)) = _
  rw [slope_of_X_ne hx]
  simp [cubic, addY, negY, negAddY]

set_option maxHeartbeats 2000000 in
lemma compositionY {x y u v : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : 4*y^2-3*x^3 ≠ 0) (hu : u ≠ 0) (huv : u*v = 3) :
    vy v (vx u x y) (vy u x y) =
      -((y-dy x y)/(x-dx x y)*(((y-dy x y)/(x-dx x y))^2-x-dx x y-x)+y) := by
  have hs : (y-dy x y)/(x-dx x y) =
      8*y^3/(3*x*(4*y^2-3*x^3)) - 3*x^2/(2*y) := by
    have e : x - dx x y = 3*x*(4*y^2-3*x^3)/(4*y^2) := by
      unfold dx
      field_simp
      ring
    unfold dy
    rw [e]
    unfold dx
    generalize ht' : 4*y^2-3*x^3 = a at ht ⊢
    field_simp
    grind +ring
  rw [hs, show v = 3/u by field_simp; linarith]
  unfold vy vx dx
  generalize ht' : 4*y^2-3*x^3 = a at ht ⊢
  field_simp
  grind +ring

theorem velu_pair {b c u v : ℚ} (hb : b ≠ 0) (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (s : u^6*c = -27*b) (t : v^6*b = -27*c) (huv : u*v = 3) (P : pt b) :
    velu hb hv t (velu hc hu s P) = (3 : ℕ) • P := by
  cases P with
  | zero => change (0 : pt b) = (3 : ℕ) • (0 : pt b); simp
  | some x y h =>
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro eq
        have := curveEq h
        simp [hx, eq, Ne.symm hb] at this
      rw [flex h hy (by simp [hx])]
      simp [velu, hx]
    rw [velu_some hc hu s h hx]
    by_cases ht : 4*y^2-3*x^3 = 0
    · have hy : y ≠ 0 := by intro e; simp [e, hx] at ht
      rw [flex h hy (by simp [ht])]
      simp [velu, vx, ht]
    have hz : vx u x y ≠ 0 := by unfold vx; positivity
    rw [velu_some hb hv t _ hz]
    apply ordinate_inj
    change some (vy v (vx u x y) (vy u x y)) = _
    by_cases hy : y = 0
    · have hy' : y = (cubic b).negY x y := by simp [negY, cubic, hy]
      rw [show (3 : ℕ) = 1 + 2 from rfl, add_smul, one_smul, two_smul,
        Point.add_self_of_Y_eq hy', add_zero]
      simp [ordinate, vy, hy]
    obtain ⟨g, e⟩ := twice h hy
    have hs : x ≠ dx x y := by
      intro he
      unfold dx at he
      field_simp at he
      grind +ring
    rw [show (3 : ℕ) = 1 + 2 from rfl, add_smul, one_smul, two_smul, e, secantY h g hs,
      compositionY hx hy ht hu huv]

def phi {n : ℕ} (hn : 0 < n) : E n → Ed n :=
  velu (by positivity) (u := 3) (by norm_num) (by ring)

def dual {n : ℕ} (hn : 0 < n) : Ed n → E n :=
  velu (by positivity) (u := 1) (by norm_num) (by ring)

theorem dual_phi {n : ℕ} (hn : 0 < n) (P : E n) :
    dual hn (phi hn P) = (3 : ℕ) • P :=
  velu_pair _ _ _ _ _ _ (by norm_num) P

theorem phi_dual {n : ℕ} (hn : 0 < n) (P : Ed n) :
    phi hn (dual hn P) = (3 : ℕ) • P :=
  velu_pair _ _ _ _ _ _ (by norm_num) P

end CubicTwistsAndSumOfTwoCubes
