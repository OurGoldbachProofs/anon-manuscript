import ExactOddAsymptotic.UniversalBreach.Geometry

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.UniversalBreach

def cost (a t m : ℚ) : ℚ := a+4*t-m
def tau (a t r j : ℚ) : ℚ :=
  min (4*t) (min (2*(a+t)-r) (max 0 (r+t-a+j)))

theorem holder_cost (a t m r w : ℚ) (hr : r+m=1+t) :
    -4*(1+t)+3*(r+m-a)+4*(a+t)+r+w = cost a t m+w := by
  unfold cost
  linarith

theorem reflection_gap {a t r m : ℚ} (hc : 0 ≤ cost a t m) :
    cost a t m < tau a t r 0 ↔
    a<m ∧ 2*t+r-m<a ∧ 2*a<r+m-3*t := by
  unfold tau
  rw [lt_min_iff,lt_min_iff,lt_max_iff]
  unfold cost at *
  constructor
  · rintro ⟨ha,hb,hz|hz⟩
    · linarith
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨ha,hb,hz⟩
    exact ⟨by linarith,by linarith,Or.inr (by linarith)⟩

theorem theta_lift {a t r j : ℚ} (h : 0 ≤ j) : tau a t r j-j ≤ tau a t r 0 := by
  have h₁ : tau a t r j ≤ 4*t := min_le_left _ _
  have h₂ : tau a t r j ≤ 2*(a+t)-r :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have h₃ : tau a t r j ≤ max 0 (r+t-a+j) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  unfold tau
  unfold tau at h₁ h₂ h₃
  refine le_min (by linarith) (le_min (by linarith) ?_)
  rcases le_total 0 (r+t-a+j) with hp|hp
  · have hh := h₃.trans (max_eq_right hp).le
    exact le_trans (by linarith : min (4*t) (min (2*(a+t)-r) (max 0 (r+t-a+j)))-j ≤
      r+t-a+0) (le_max_right _ _)
  · have hh := h₃.trans (max_eq_left hp).le
    exact le_trans (by linarith : min (4*t) (min (2*(a+t)-r) (max 0 (r+t-a+j)))-j ≤
      0) (le_max_left _ _)

theorem ceilings (u v a : ℚ) :
    2*(a+(1-u-v))-(1-v)-cost a (1-u-v) (1-u)=a-(2-u-3*v) ∧
    (1-v)+(1-u-v)-a-cost a (1-u-v) (1-u)=2*(u+v-1/2-a) ∧
    (1-u)/2-(2-u-3*v)=(u+6*v-3)/2 ∧
    u+v-1/2-(1-u-(u+v)/3)=(14*u+8*v-9)/6 := by
  unfold cost
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem bootstrap {u v a : ℚ} (h : Breach u v)
    (lo : (1-u)/2 ≤ a) (hi : a ≤ 1-u-(u+v)/3) :
    cost a (1-u-v) (1-u) < tau a (1-u-v) (1-v) 0 := by
  rcases h with ⟨⟨hu,huv,_,hw⟩,ha,hb⟩
  have hc : 0 ≤ cost a (1-u-v) (1-u) := by unfold cost; linarith
  rw [reflection_gap hc]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem thresholds {u v : ℚ} (h : Rem u v) :
    (1+v-u)/4 < (1-u)/2 ∧ (1+v-u)/4 ≤ 2-u-3*v ∧
    ((u+v)/3 < (1+v-u)/4 ↔ 7*u+v<3) ∧
    (1-u-(1+v-u)/4<u+v-1/2 ↔ 5<7*u+5*v) := by
  rcases h with ⟨_,a,b,c⟩
  refine ⟨by linarith,by linarith,?_,?_⟩ <;> constructor <;> intro hh <;> linarith

theorem six_row_wall {u v a : ℚ} (h : Rem u v) :
    ¬ (3*(a+(1-u-v))-(1-v)>a+6*(1-u-v)-(1-u) ∧
        1-v-2*(a-(1-u-v))>a+6*(1-u-v)-(1-u)) := by
  rintro ⟨x,y⟩
  linarith [h.2.1,h.2.2.2]

theorem interpolate {a b s : ℚ} (ha : a ≤ 0) (hb : b ≤ 0)
    (lo : 0 ≤ s) (hi : s ≤ 1) : s*a+(1-s)*b ≤ 0 :=
  add_nonpos (mul_nonpos_of_nonneg_of_nonpos lo ha)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi) hb)

theorem determinant (d c x w H : ℚ) (ht : H=d+c-1) :
    (H+x)+(c+x-d+w)+1-w=2*(c+x) := by linarith

theorem twisted_cost {i j r w f : ℚ} (hw : 0 ≤ w) (hf : 0 ≤ f) :
    max 0 (i-r) + max 0 (j-r) ≤
    2*(w+f) + max 0 (i-r-w-f) + max 0 (j+w-r-w-f) := by
  have a : max 0 (i-r) ≤ w+f+max 0 (i-r-w-f) :=
    max_le (by linarith [le_max_left (0:ℚ) (i-r-w-f)])
      (by linarith [le_max_right (0:ℚ) (i-r-w-f)])
  have b : max 0 (j-r) ≤ f+max 0 (j+w-r-w-f) :=
    max_le (by linarith [le_max_left (0:ℚ) (j+w-r-w-f)])
      (by linarith [le_max_right (0:ℚ) (j+w-r-w-f)])
  linarith

theorem tri_margin {z a v : ℚ} (hz : z=(1-v)/2) :
    2-a-z-5*z=3*v-1-a ∧ 2-7*(1-v)/2+z=3*v-1 := by
  constructor <;> linarith

theorem kl_exponents (r z g : ℚ) :
    2*((3*r-1+g)-r)-(r-z)=3*r+z-2+2*g ∧
    2*((3*r-1+g)-r)+(z+2*(r-z))/2-(3*r-1+g)=2*r-1-z/2+g := by
  constructor <;> ring

theorem kl_window {u v z g : ℚ} (lo : (u+v)/3 ≤ z) (hi : z ≤ (1-v)/2)
    (hg : 6*g<u+13*v-6) :
    3*(1-v)+z-2+2*g<0 ∧ 2*(1-v)-1-z/2+g<0 := by
  constructor <;> linarith

theorem kl_local_cost {p q e : ℚ} (hp : 0 ≤ p) (hq : 0 ≤ q) (he : e ≤ p+q) :
    -4*(p+q)+q ≤ 0 ∧ -2*(p+q)+e-p/2-q ≤ 0 := by
  constructor <;> linarith

theorem kl_sum (d e : ℚ) : d + (e-d) = e := by ring

theorem diagonal_exponent (d p g l s : ℚ) :
    2*s*((l*d-1+g)-(l-1)*d/2)-s*(d-p) = s*(l*d+p-2+2*g) := by ring

theorem larger_box_cost {u v e p g l s : ℚ}
    (h : Rem u v) (he : e ≤ v) (hp : 0 ≤ p) (hg : 0 ≤ g)
    (hl : 4 ≤ l) (hs : 1 ≤ s) :
    2*s/11 ≤ 2*s*((l*(1-e)-1+g)-(l-1)*(1-e)/2)-s*((1-e)-p) := by
  rw [diagonal_exponent]
  have hd : 6/11 ≤ 1-e := by
    rcases h with ⟨_,_,ha,hb⟩
    linarith
  have hld := mul_le_mul_of_nonneg_right hl (show 0 ≤ 1-e by linarith)
  have hh : 2/11 ≤ l*(1-e)+p-2+2*g := by linarith
  linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ s by linarith)]

theorem exact_uniform_bridge {u v : ℚ} (h : Rem u v) :
    let d := 1-v
    let p := (u+v)/3
    min ((2-3*d-p)/2) (1-2*d+p/2) = (u+13*v-6)/6 := by
  rcases h with ⟨_,_,_,hw⟩
  dsimp
  rw [min_eq_right (by linarith)]
  ring

theorem balanced_ceiling (u v : ℚ) :
    (1-v)/2 - (2-u-3*v) = (2*u+5*v-3)/2 ∧
    1-2*(1-v)+(1-v)/4=(7*v-3)/4 := by
  constructor <;> ring

end ExactOddAsymptotic.UniversalBreach
