import CondensedFrontier.LowerOperator

/-! Affine transport of the four-charge comparison to a nearby radius. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
noncomputable section
namespace CondensedApex.Lower
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding total

def headRoot : ℝ := 176535448922008297161 / 10^20
def boost : ℝ := headRoot^2 - 1
def inc : ℝ := boost - g
def amount : ℝ := (boost + 4)^2
def principal : ℝ := (boost + 1)*(boost + 4)
def cutoff : ℝ := 8106726305695703242814 / 10^21

def value (x : Data) := 4 + 2*x.e + boost*(x.r + x.s) + boost^2*x.p

lemma value_ge (x : Data) : 4 ≤ value x := by
  unfold value boost headRoot
  linarith only [x.he,x.hr,x.hs,x.hp]

def debited (x n : ℝ) := x - principal + base - inc*n/2

/-- The envelope of the largest entry transports with an affine debit.
The old excess is used before the change in the weights. -/
lemma debit {x : Data} {c d f n : ℝ} (hx : Controlled c d f x)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hn : x.e + g*(c+d) + g^2*f ≤ n) (hu : n ≤ 6) :
    debited (value x) (n + inc*(c+d) + (boost^2-g^2)*f) ≤
      bill x + 3*(inc*(c+d) + (boost^2-g^2)*f) := by
  have ha := individual x.he hc hd hf x.hr x.hs hx.row hx.col hx.cap x.rel
    (le_refl _) ((le_trans hn hu))
  unfold base charge g at ha
  unfold g at hn
  unfold debited value principal base bill charge inc boost headRoot g
  linarith only [ha,hn,hx.cap,hc,hd,hf]

lemma faces {x y z w : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (h : root x + root y + root z + root w < cutoff) :
    let a := slope x
    let b := slope y
    let c := slope z
    let d := slope w
    let k := linear a b c d (x+y+z+w) x (z+w) w
    k < linear a b c d amount principal (8+boost) 4 ∧
    k < linear a b c d (amount+2) (principal+inc/2) 8 4 ∧
    k < linear a b c d (amount+3) (principal+3*(4+boost)/4) 8 4 ∧
    k < linear a b c d (amount+12) amount 8 4 := by
  have aux (a b c d t f l : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (hd : 0 ≤ d) (hp : cutoff ≤ a+b+c+d)
      (h₁ : a^3 ≤ f) (h₂ : b^3 ≤ t-f-l) (h₃ : c^3 ≤ l-4) (h₄ : d^3 ≤ 4) :
      linear (slope x) (slope y) (slope z) (slope w) (x+y+z+w) x (z+w) w <
        linear (slope x) (slope y) (slope z) (slope w) t f l 4 := by
    unfold linear
    linarith only [support hx ha,support hy hb,support hz hc,support hw hd,h,hp,
      mul_le_mul_of_nonneg_left h₁ (slope_nonneg x),
      mul_le_mul_of_nonneg_left h₂ (slope_nonneg y),
      mul_le_mul_of_nonneg_left h₃ (slope_nonneg z),
      mul_le_mul_of_nonneg_left h₄ (slope_nonneg w)]
  refine ⟨aux (2671294197032371219252/10^21) (2019227308396506379747/10^21)
      (1828803748298626169064/10^21) (1587401051968199474751/10^21)
      _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    aux (2671294/10^6) (2311400/10^6) (1587401/10^6) (1587401/10^6)
      _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    aux (2870376/10^6) (2061589/10^6) (1587401/10^6) (1587401/10^6)
      _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    aux (3344523149791104818561/10^21) (1587401051968199474751/10^21)
      (1587401051968199474751/10^21) (1587401051968199474751/10^21)
      _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals norm_num [cutoff,amount,principal,inc,boost,headRoot,g]

lemma slope_ratio {x y : ℝ} (hx : 4 ≤ x) (hy : 4 ≤ y) (hu : x ≤ 50) :
    0 ≤ slope x - (slope y - slope x)*inc/4 := by
  have hX : root x ≤ 4 := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
    rw [root_cube (by linarith)]
    linarith
  have hY : 1 ≤ root y := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
    rw [root_cube (by linarith)]
    linarith
  have lt : (3 * (4:ℝ)^2)⁻¹ ≤ slope x :=
    inv_anti₀ (by have := root_pos (show 0 < x by linarith); positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (root_nn (by linarith : 0 ≤ x)) hX _) (by norm_num))
  have gt : slope y ≤ (3 * (1:ℝ)^2)⁻¹ :=
    inv_anti₀ (by norm_num) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hY _) (by norm_num))
  unfold inc boost headRoot g
  linarith only [lt,gt]

lemma transported {x y z w n h : ℝ}
    (hxy : y ≤ x) (hyz : z ≤ y) (hzw : w ≤ z) (hw : 4 ≤ w)
    (eq : x+y+z+w = amount + 2*n)
    (hn : 0 ≤ n) (hh : 0 ≤ h) (ht : 8 + boost*h ≤ z+w)
    (primary : n ≤ 6 → debited x n ≤ base + (4+g)/2*n)
    (reserve : 1 ≤ n+h)
    (secondary : n ≤ 6 → debited x n ≤ base + 3/2*(4+g)*(n+h-1)) :
    cutoff ≤ root x + root y + root z + root w := by
  by_contra! bad
  have hp : 0 < w := by linarith only [hw]
  have hz := hp.trans_le hzw
  have hy := hz.trans_le hyz
  have hx := hy.trans_le hxy
  obtain ⟨p,q,r,s⟩ := faces hx hy hz hp bad
  rw [eq] at p q r s
  have ha := slope_order hy hxy
  have hb := slope_order hz hyz
  have hc := slope_order hp hzw
  have h₁ := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hc)
  have h₂ := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hb)
  rcases le_total n 6 with hu|hu
  · let l := (slope y - slope x)*inc/4
    let t := slope y-l+(slope z-slope y)*(boost/g)
    have hv : x ≤ 50 := by
      unfold amount boost headRoot at eq
      linarith only [eq,hu,hz,hy,hp]
    have ht' : slope y-l ≤ t := le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr hb) (by norm_num [boost,headRoot,g]))
    apply clash (x := debited x n) (z := 8+g*h) (w := 4)
      (show slope x-l ≤ slope y-l by linarith only [ha]) ht' (le_refl _) hn hh (le_refl _) (le_refl _)
      primary reserve secondary _ (slope_ratio (by linarith) (by linarith) hv)
    · unfold gap linear t l debited total base principal inc boost headRoot g
      simp only [linear,amount,principal,inc,boost,headRoot,g] at p q r s
      unfold boost headRoot at h₂
      exact ⟨by linarith only [p,h₁,h₂],by linarith only [q,h₁,h₂],
        by linarith only [r,h₁,h₂],by linarith only [s,h₁,h₂]⟩
    · have h₃ := primary hu
      simp only [total,base,g] at h₃ ⊢
      linarith only [h₃,hu]
  · have h₃ := mul_le_mul_of_nonneg_left
      (show x ≤ amount + 2*n-12 by linarith only [eq,hyz,hzw,hw]) (sub_nonneg.mpr ha)
    have h₄ := mul_nonneg (slope_nonneg x) (sub_nonneg.mpr hu)
    have h₅ := mul_le_mul_of_nonneg_left
      (show 8 ≤ z+w by linarith only [hzw,hw]) (sub_nonneg.mpr hb)
    unfold linear at s
    linarith only [s,h₁,h₃,h₄,h₅]

end CondensedApex.Lower
