import CondensedZenith.FakeBudget

/-! Scope of the inequalities used by the two readers.
These are barriers for the indicated budget models only. -/

noncomputable section
namespace CondensedZenith.Fake

def critical (c : ℝ) := c * (1+2*c) / slope c

def limit (c : ℝ) := 2*c^3 / slope c

def localPrice (c b x : ℝ) :=
  c*b*x*(1-x) + (2*c^2*x-b*x^2/2)/(1+2*c)

theorem minimax {c : ℝ} (hc : 0 < c) (b : ℝ) :
    0 < critical c ∧ critical c < 1 ∧ localPrice c b (critical c) = limit c := by
  have hd : 0 < slope c := by unfold slope; positivity
  refine ⟨by unfold critical; positivity,
    (div_lt_one hd).mpr (by unfold slope; linarith),?_⟩
  have hp : 0 < 1+2*c := by positivity
  unfold localPrice critical limit
  field_simp
  unfold slope
  ring

def direct (b x : ℝ) := b*x*(1-x)+2*x/3-b*x^2/6

def pooled (b x : ℝ) := 2/3-b*x^2/6

def restart (b x tail : ℝ) := b*x*(1-x) + tail*x

/-- At a single point all three candidate prices are at least four sevenths,
even if the aspect can be set afresh at every restart. -/
theorem three_prices (b : ℝ) {tail : ℝ} (ht : 4/7 ≤ tail) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧
      4/7 ≤ direct b x ∧ 4/7 ≤ pooled b x ∧ 4/7 ≤ restart b x tail := by
  unfold direct pooled restart
  by_cases h : b ≤ 4/7
  · refine ⟨1,by norm_num,le_rfl,?_,?_,?_⟩ <;> linarith only [h,ht]
  have hb : 0 < b := by linarith
  refine ⟨4/(7*b),by positivity, (div_le_one (by positivity : 0 < 7*b)).mpr
    (by linarith),?_,?_,?_⟩ <;> field_simp <;> linarith only [h,ht]

def betweenPrice (b x y : ℝ) :=
  (b*x*(1-x)+2*(b*y*(1-y)+y)-b*x*(y-x)-b*x^2/2)/3

theorem interpolate {b x y a : ℝ} (hb : 0 ≤ b) (hx : x ≤ y) (hy : y ≤ 1)
    (hd : a ≤ direct b x) (hp : a ≤ pooled b x) :
    a ≤ betweenPrice b x y := by
  by_cases h : x < 1
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
    have hu := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hy)
    have hv := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hx)
    have hw := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hx))
      (mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr h.le))
    unfold direct at hu
    unfold pooled at hv
    unfold betweenPrice
    linarith only [hu,hv,hw]
  have he : x = 1 := by linarith
  have he' : y = 1 := by linarith
  rw [he,he']
  rw [he] at hd
  unfold direct at hd
  unfold betweenPrice
  linarith only [hd]

def enough : ℕ → ℝ → Prop
  | 0, a => 4/7 ≤ a
  | n+1, a => ∃ b : ℝ, 0 ≤ b ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
      (∃ y : ℝ, x ≤ y ∧ y ≤ 1 ∧ betweenPrice b x y ≤ a) ∨
      ∃ t : ℝ, enough n t ∧ restart b x t ≤ a

theorem finite_stages {n : ℕ} {a : ℝ} (ha : enough n a) : 4/7 ≤ a := by
  induction n generalizing a with
  | zero => exact ha
  | succ n ih =>
    obtain ⟨b,hb,h⟩ := ha
    obtain ⟨x,hx,hx',hd,hp,hr⟩ := three_prices b le_rfl
    rcases h x hx hx' with ⟨y,hy,hy',h⟩ | ⟨t,ht,h⟩
    · exact (interpolate hb hy hy' hd hp).trans h
    exact hr.trans ((add_le_add_right (mul_le_mul_of_nonneg_right (ih ht) hx.le) _).trans h)

/-- Integral levels with a finite-dimensional correction.
The three prices have been multiplied by 42uw. -/
def integral (u w l : ℝ) : Prop :=
  24*u*w ≤ 7*(6*l*(u-l)+4*l*w-l*(l-1)) ∧
  24*u*w ≤ 7*(4*u*w-l*(l-1)) ∧
  24*u*w ≤ 42*l*(u-l)+24*l*w

lemma rounding {u w l : ℝ} (hl : 0 ≤ l) (hu : l ≤ u) (hw : 0 ≤ w)
    (hb : 7*l ≤ 4*w+7) (he : 4*w ≤ 7*l ∨ l = u) : integral u w l := by
  unfold integral
  have h := mul_le_mul_of_nonneg_left hb hl
  have h' := mul_le_mul_of_nonneg_right hu hw
  rcases he with he | he
  · have ht := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr he)
    constructor
    · linarith only [h,ht]
    exact ⟨by linarith only [h,h'],by linarith only [ht]⟩
  subst l
  exact ⟨by linarith only [h],by linarith only [h],by linarith⟩

theorem discrete_barrier (u w : ℕ) (hu : 0 < u) (hw : 0 < w) :
    ∃ l : ℕ, 0 < l ∧ l ≤ u ∧ integral u w l := by
  let l := min u ((4*w+6)/7)
  refine ⟨l,by unfold l; omega,by unfold l; omega,
    rounding (Nat.cast_nonneg _) (by exact_mod_cast (show l ≤ u by unfold l; omega))
      (Nat.cast_nonneg _) ?_ ?_⟩
  · exact_mod_cast (show 7*l ≤ 4*w+7 by unfold l; omega)
  exact_mod_cast (show 4*w ≤ 7*l ∨ l = u by unfold l; omega)

end CondensedZenith.Fake
