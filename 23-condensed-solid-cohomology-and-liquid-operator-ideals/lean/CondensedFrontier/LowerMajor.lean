import CondensedFrontier.LowerCosts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price

def slope (x : ℝ) : ℝ := (3 * (root x)^2)⁻¹

lemma slope_nonneg (x : ℝ) : 0 ≤ slope x := by
  unfold slope
  positivity

lemma slope_order {u v : ℝ} (hu : 0 < u) (h : u ≤ v) : slope v ≤ slope u := by
  have hp := root_pos hu
  unfold slope
  exact inv_anti₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (root_mono hu.le h) _) (by norm_num))

lemma support {u l : ℝ} (hu : 0 < u) (hl : 0 ≤ l) :
    l ≤ root u + slope u * (l^3-u) := by
  have hp := root_pos hu
  have ht := CondensedAnalytic.OperatorIdeals.C1.tangent hp.le hl
  rw [root_cube hu.le] at ht
  unfold slope
  rw [← sub_le_iff_le_add', inv_mul_eq_div,le_div_iff₀ (by positivity)]
  linarith only [ht]

def linear (a b c d t z w v : ℝ) := b*t-(b-a)*z+(c-b)*w+(d-c)*v

def gap (a b c d k : ℝ) : Prop :=
  k < linear a b c d total base (8+g) 4 ∧
  k < linear a b c d (total+2) base 8 4 ∧
  k < linear a b c d (total+3) (base+3*(4+g)/4) 8 4 ∧
  k < linear a b c d (total+12) total 8 4

lemma gaps {x y z w : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (h : root x + root y + root z + root w < target) :
    gap (slope x) (slope y) (slope z) (slope w)
      (linear (slope x) (slope y) (slope z) (slope w) (x+y+z+w) x (z+w) w) := by
  have aux (a b c d t f l : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (hd : 0 ≤ d) (hp : target ≤ a+b+c+d)
      (h₁ : a^3 ≤ f) (h₂ : b^3 ≤ t-f-l) (h₃ : c^3 ≤ l-4) (h₄ : d^3 ≤ 4) :
      linear (slope x) (slope y) (slope z) (slope w) (x+y+z+w) x (z+w) w <
        linear (slope x) (slope y) (slope z) (slope w) t f l 4 := by
    unfold linear
    linarith only [support hx ha,support hy hb,support hz hc,support hw hd,h,hp,
      mul_le_mul_of_nonneg_left h₁ (slope_nonneg x),
      mul_le_mul_of_nonneg_left h₂ (slope_nonneg y),
      mul_le_mul_of_nonneg_left h₃ (slope_nonneg z),
      mul_le_mul_of_nonneg_left h₄ (slope_nonneg w)]
  refine ⟨aux (267128736/10^8) (201922471/10^8) (182880216/10^8) (158740105/10^8)
      _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    aux (267128736/10^8) (231143529/10^8) (158740105/10^8) (158740105/10^8)
      _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    aux (287037028/10^8) (206158708/10^8) (158740105/10^8) (158740105/10^8)
      _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    aux (334451737/10^8) (158740105/10^8) (158740105/10^8) (158740105/10^8)
      _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals norm_num [total,base,g,target]

lemma clash {a b c d n x w z h : ℝ}
    (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) (hn : 0 ≤ n) (hh : 0 ≤ h)
    (hs : 4 ≤ w) (ht : 8+g*h ≤ z)
    (h₁ : n ≤ 6 → x ≤ base+(4+g)/2*n)
    (h₂ : 1 ≤ n+h)
    (h₃ : n ≤ 6 → x ≤ base+3/2*(4+g)*(n+h-1))
    (h₄ : x ≤ total+2*n-12) (he : 0 ≤ a)
    (hg : gap a b c d (linear a b c d (total+2*n) x z w)) : False := by
  obtain ⟨p,q,r,s⟩ := hg
  have hd := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hc)
  have hj := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hb)
  have hk := mul_le_mul_of_nonneg_left
    (show 8 ≤ z by unfold g at ht; linarith only [ht,hh]) (sub_nonneg.mpr hb)
  simp only [linear,total,base,g] at p q r s
  rcases le_total 6 n with h₆|h₆
  · unfold total g at h₄
    linarith only [s,hk,hd,mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr ha),
      mul_nonneg he (sub_nonneg.mpr h₆)]
  have hfirst := mul_le_mul_of_nonneg_left (h₁ h₆) (sub_nonneg.mpr ha)
  have hthird := mul_le_mul_of_nonneg_left (h₃ h₆) (sub_nonneg.mpr ha)
  unfold base g at hfirst hthird
  unfold g at hj
  rcases le_total (3/2) n with h₅|h₅
  · rcases eq_or_lt_of_le h₆ with h'|h'
    · subst n
      linarith only [s,hk,hd,hfirst]
    linarith only [hk,hd,hfirst,
      mul_lt_mul_of_pos_left r (sub_pos.mpr h'),
      mul_le_mul_of_nonneg_left s.le (sub_nonneg.mpr h₅)]
  rcases le_total (1-2*n/3) h with h₇|h₇
  · rcases eq_or_lt_of_le hn with h'|h'
    · subst n
      linarith only [p,hfirst,hd,hj,mul_le_mul_of_nonneg_left h₇ (sub_nonneg.mpr hb)]
    linarith only [hfirst,hd,hj,mul_le_mul_of_nonneg_left h₇ (sub_nonneg.mpr hb),
      mul_lt_mul_of_pos_left r h',mul_le_mul_of_nonneg_left p.le (sub_nonneg.mpr h₅)]
  have hu : 0 ≤ 3-3*h-2*n := by linarith only [h₇]
  have hv : 0 ≤ 2*(n+h-1) := by linarith only [h₂]
  have hsum : 0 < h*(linear a b c d total base (8+g) 4-linear a b c d (total+2*n) x z w)
      + (3-3*h-2*n)*(linear a b c d (total+2) base 8 4-linear a b c d (total+2*n) x z w)
      + 2*(n+h-1)*(linear a b c d (total+3) (base+3*(4+g)/4) 8 4-
        linear a b c d (total+2*n) x z w) := by
    unfold linear total base g
    have hpos : 0 < h ∨ 0 < 3-3*h-2*n ∨ 0 < 2*(n+h-1) := by
      by_contra! hj
      linarith only [hj.1,hj.2.1,hj.2.2]
    rcases hpos with hp|hp|hp
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (mul_pos hp (sub_pos.mpr p)) (mul_nonneg hu (sub_nonneg.mpr q.le)))
        (mul_nonneg hv (sub_nonneg.mpr r.le))
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
        (mul_nonneg hh (sub_nonneg.mpr p.le)) (mul_pos hp (sub_pos.mpr q)))
        (mul_nonneg hv (sub_nonneg.mpr r.le))
    · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hh (sub_nonneg.mpr p.le))
        (mul_nonneg hu (sub_nonneg.mpr q.le))) (mul_pos hp (sub_pos.mpr r))
  unfold linear total base g at hsum
  linarith only [hsum,hthird,hj,hd]

end CondensedFrontier.Lower
