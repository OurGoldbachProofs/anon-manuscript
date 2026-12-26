import CondensedApex.LowerSlopes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedApex.Rigidity
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price

structure Expansion (t b l x : ℝ) : Prop where
  lo : 1 ≤ b
  hi : b ≤ 7
  size : |x-b| ≤ 20*t
  error : x-b-l ≤ 4*t^2
  nonneg : 0 ≤ x

variable {a t b c l m x y : ℝ}

lemma connect (ht : 0 < t) (hu : t ≤ 1/10^7)
    (hb : 1 ≤ b) (hc : b ≤ 7) (hl : |l| ≤ 10*t)
    (hp : 0 ≤ x-b-l) (hq : x-b-l ≤ 4*t^2) : Expansion t b l x := by
  have ht₂ : t^2 ≤ t := by
    linarith only [mul_le_mul_of_nonneg_right hu ht.le,ht]
  rw [abs_le] at hl
  refine ⟨hb,hc,abs_le.mpr ⟨by linarith,by linarith⟩,hq,by linarith⟩

lemma expansion_cost (ht : 0 < t) (hu : t ≤ 1/10^7)
    (hx : Expansion t b l x) (hy : Expansion t c m y) :
    root (x*y) ≤ root (b*c) + CondensedFrontier.Lower.slope (b*c)*(l*c+b*m)
      + t/10000 := by
  have h₁ : (x-b)*(y-c) ≤ 400*t^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul hx.size hy.size (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hb : 0 ≤ b := by linarith only [hx.lo]
  have hc : 0 ≤ c := by linarith only [hy.lo]
  have hbc : 1 ≤ b*c := by linarith only [mul_le_mul hx.lo hy.lo zero_le_one hb]
  have hs : x*y-b*c ≤ l*c+b*m+456*t^2 := by
    linarith only [h₁,mul_le_mul_of_nonneg_left hx.error hc,
      mul_le_mul_of_nonneg_left hy.error hb,
      mul_le_mul_of_nonneg_right hx.hi (sq_nonneg t),
      mul_le_mul_of_nonneg_right hy.hi (sq_nonneg t)]
  have hp : CondensedFrontier.Lower.slope (b*c) ≤ 1 := by
    have h := slope_order (show (0:ℝ) < 1 by norm_num) hbc
    have hroot : root 1 = 1 := by norm_num [root]
    refine h.trans ?_
    rw [CondensedFrontier.Lower.slope,hroot]
    norm_num
  have ha := support (lt_of_lt_of_le zero_lt_one hbc)
    (root_nn (mul_nonneg hx.nonneg hy.nonneg))
  rw [root_cube (mul_nonneg hx.nonneg hy.nonneg)] at ha
  linarith only [ha,mul_le_mul_of_nonneg_left hs (slope_nonneg (b*c)),
    mul_le_mul_of_nonneg_right hp (sq_nonneg t),mul_le_mul_of_nonneg_right hu ht.le,ht]

def high (a : ℝ) (u : Vec) := (a+u 0)^2
def solo (u : Vec) (i : I) := (1+u i)^2
def normSq (a : ℝ) (u : Vec) := high a u+solo u 1+solo u 2+solo u 3
def rest (u : Vec) (i : I) := solo u 1+solo u 2+solo u 3-solo u i

structure Motion (t : ℝ) (u : Vec) : Prop where
  pos : 0 < t
  tiny : t ≤ 1/10^7
  cent : u 0+u 1+u 2+u 3 = 0
  small : ∀ i, |u i| ≤ t

variable {u : Vec}

lemma Motion.sq (hu : Motion t u) (i : I) : (u i)^2 ≤ t^2 :=
  sq_le_sq.mpr ((hu.small _).trans (le_abs_self t))

lemma Motion.linear (hu : Motion t u) (i : I) {r : ℝ} (hr : |r| ≤ 4) :
    |r*u i| ≤ 4*t := by
  rw [abs_mul]
  exact mul_le_mul hr (hu.small i) (abs_nonneg _) (by norm_num)

lemma solo_exp (hu : Motion t u) (i : I) : Expansion t 1 (2*u i) (solo u i) := by
  have h := (abs_le.mp (hu.small i))
  have := hu.pos
  apply connect hu.pos hu.tiny le_rfl (by norm_num) (abs_le.mpr ⟨by linarith,by linarith⟩)
  · unfold solo
    linarith only [sq_nonneg (u i)]
  · unfold solo
    linarith only [hu.sq i,sq_nonneg t]

lemma double_exp (hu : Motion t u) (i : I) : Expansion t 2 (4*u i) (2*solo u i) := by
  have h := (abs_le.mp (hu.small i))
  have := hu.pos
  apply connect hu.pos hu.tiny (by norm_num) (by norm_num) (abs_le.mpr ⟨by linarith,by linarith⟩)
  · unfold solo
    linarith only [sq_nonneg (u i)]
  · unfold solo
    linarith only [hu.sq i,sq_nonneg t]

lemma high_exp (ha : window a) (hu : Motion t u) :
    Expansion t (a^2) (2*a*u 0) (high a u) := by
  obtain ⟨h₁,h₂⟩ := parameter ha
  have h := hu.linear 0 (r := 2*a) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have := hu.pos
  apply connect hu.pos hu.tiny (by nlinarith only [h₁]) (by nlinarith only [h₁,h₂])
    (by linarith)
  · unfold high
    linarith only [sq_nonneg (u 0)]
  · unfold high
    linarith only [hu.sq 0,sq_nonneg t]

lemma joined_exp (ha : window a) (hu : Motion t u) (i : I) :
    Expansion t (P a) (2*a*u 0+2*u i) (high a u+solo u i) := by
  obtain ⟨h₁,h₂⟩ := parameter ha
  have h := hu.linear 0 (r := 2*a) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have k := hu.linear i (r := 2) (by norm_num)
  have := hu.pos
  apply connect hu.pos hu.tiny (by unfold P; nlinarith only [h₁])
    (by unfold P; nlinarith only [h₁,h₂])
    ((abs_add_le _ _).trans (by linarith only [h,k,this]))
  · unfold high solo P
    linarith only [sq_nonneg (u 0),sq_nonneg (u i)]
  · unfold high solo P
    linarith only [hu.sq 0,hu.sq i,sq_nonneg t]

lemma rest_exp (hu : Motion t u) (i : I) (hi : i ≠ 0) :
    Expansion t 2 (-2*(u 0+u i)) (rest u i) := by
  have := hu.pos
  have h := abs_le.mp (hu.small 0)
  have k := abs_le.mp (hu.small i)
  apply connect hu.pos hu.tiny (by norm_num) (by norm_num)
    (abs_le.mpr ⟨by linarith, by linarith⟩)
  · unfold rest solo
    have hix := (by decide : ∀ j : I, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3) i hi
    rcases hix with rfl|rfl|rfl <;> linarith only [hu.cent, sq_nonneg (u 1),sq_nonneg (u 2),sq_nonneg (u 3)]
  · unfold rest solo
    linarith only [hu.cent,hu.sq 1,hu.sq 2,hu.sq 3,sq_nonneg (u i),sq_nonneg t]

lemma norm_exp (ha : window a) (hu : Motion t u) :
    Expansion t (F a) (2*(a-1)*u 0) (normSq a u) := by
  obtain ⟨h₁,h₂⟩ := parameter ha
  have h := hu.linear 0 (r := 2*(a-1)) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have := hu.pos
  apply connect hu.pos hu.tiny (by unfold F; nlinarith only [h₁])
    (by unfold F; nlinarith only [h₁,h₂]) (by linarith)
  · unfold F normSq high solo
    linarith only [hu.cent,sq_nonneg (u 0),sq_nonneg (u 1),sq_nonneg (u 2),sq_nonneg (u 3)]
  · unfold F normSq high solo
    linarith only [hu.cent,hu.sq 0,hu.sq 1,hu.sq 2,hu.sq 3]

end CondensedApex.Rigidity
