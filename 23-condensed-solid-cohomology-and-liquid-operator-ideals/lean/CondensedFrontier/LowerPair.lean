import CondensedFrontier.LowerCosts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price

structure Data where
  e : ℝ
  r : ℝ
  s : ℝ
  p : ℝ
  he : 0 ≤ e
  hr : 0 ≤ r
  hs : 0 ≤ s
  hp : 0 ≤ p
  rel : r*s = (4+2*e)*p

def bill (x : Data) := charge x.e x.r x.s x.p
def flip (x : Data) : Data :=
  ⟨x.e,x.s,x.r,x.p,x.he,x.hs,x.hr,x.hp,(mul_comm ..).trans x.rel⟩

structure Pair (x y : Data) (c d f u v n : ℝ) : Prop where
  hc : 0 ≤ c
  hd : 0 ≤ d
  hf : 0 ≤ f
  fc : f ≤ c
  fd : f ≤ d
  hu : 0 ≤ u
  hv : 0 ≤ v
  row : x.r + y.r + u = 4 + 2*c
  col : x.s + y.s + v = 4 + 2*d
  sum : x.p + y.p ≤ 1 + 2*f
  cross : 1 ≤ y.r + u + x.s + v
  other : 1 ≤ x.r + u + y.s + v
  low : x.e + y.e + g*(c+d) + g^2*f ≤ n
  high : n+u+v ≤ 3/2

def good (x y : Data) (u v n : ℝ) : Prop :=
  1 ≤ n+u+v ∧ bill x ≤ base + 3/2*(4+g)*(n+u+v-1) ∧
    bill y ≤ base + 3/2*(4+g)*(n+u+v-1)

variable {x y : Data} {c d f u v n : ℝ}

lemma swap (h : Pair x y c d f u v n) : Pair y x c d f u v n :=
  ⟨h.hc,h.hd,h.hf,h.fc,h.fd,h.hu,h.hv,by rw [add_comm y.r x.r]; exact h.row,
    by rw [add_comm y.s x.s]; exact h.col, by rw [add_comm]; exact h.sum,
    h.other,h.cross,by linarith only [h.low],h.high⟩

lemma turn (h : Pair x y c d f u v n) : Pair (flip x) (flip y) d c f v u n :=
  ⟨h.hd,h.hc,h.hf,h.fd,h.fc,h.hv,h.hu,h.col,h.row,h.sum,
    by simp only [flip]; linarith only [h.other],
    by simp only [flip]; linarith only [h.cross],
    by simp only [flip]; rw [add_comm d c]; exact h.low,by linarith only [h.high]⟩

lemma swap_good (h : good y x u v n) : good x y u v n := ⟨h.1,h.2.2,h.2.1⟩

lemma turn_good (h : good (flip x) (flip y) v u n) : good x y u v n := by
  simpa only [good,bill,charge,flip,add_comm x.s x.r,add_comm y.s y.r,
    add_assoc n,add_comm v u] using h

lemma budget (h : Pair x y c d f u v n) :
    x.e + y.e + 2*(c+d) + 4*f + u + v ≤ 3/2 := by
  have h₁ := h.low
  unfold g at h₁
  linarith only [h₁,h.hc,h.hd,h.hf,h.high]

lemma product_bound (h : Pair x y c d f u v n) : (4+2*x.e)*(1+2*f) ≤ 7 := by
  have he : 4+2*x.e ≤ 7-16*f := by
    linarith only [budget h,h.fc,h.fd,h.hu,h.hv,y.he]
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ 1+2*f by linarith only [h.hf]),
    sq_nonneg f,h.hf]

lemma small (h : Pair x y c d f u v n)
    (hr : 3+2*c < x.r) : x.s ≤ 7/3 := by
  have hp := mul_le_mul_of_nonneg_left
    (show x.p ≤ 1+2*f by linarith only [h.sum,y.hp])
    (show 0 ≤ 4+2*x.e by linarith only [x.he])
  linarith only [hp,x.rel,product_bound h,
    mul_le_mul_of_nonneg_right (show 3 ≤ x.r by linarith only [hr,h.hc]) x.hs]

lemma impossible (h : Pair x y c d f u v n)
    (hx : x.r ≤ 2+x.e+4*c) (hy : y.r ≤ 2+y.e+4*c)
    (kx : x.s ≤ 2+x.e+4*d) (ky : y.s ≤ 2+y.e+4*d) : False := by
  have r := surplus_pair x.he y.he h.hc h.hu hx hy h.row
  have s := surplus_pair x.he y.he h.hd h.hv kx ky h.col
  linarith only [r,s,bilinear x.he x.hr x.hs x.rel,bilinear y.he y.hr y.hs y.rel,
    h.sum,budget h,h.row,h.col]

lemma opposite (h : Pair x y c d f u v n)
    (hr : 4+2*c-x.r ≤ x.e+2*c)
    (hs : 3+2*d < y.s) (ht : 4+2*d-y.s ≤ y.e+2*d) :
    1 ≤ n+u+v ∧ bill x ≤ base + 3/2*(4+g)*(n+u+v-1) := by
  have low := h.low
  unfold g at low
  have hu := h.hu
  have hv := h.hv
  have hn : 1 ≤ n := by
    linarith only [low,h.hc,h.hd,h.hf,h.row,h.col,h.cross,hr,ht]
  refine ⟨by linarith,?_⟩
  have hm : bill x - base ≤ g*(n-1) := by
    unfold bill charge base g
    linarith only [x.he,h.hc,h.hd,h.hf,h.sum,y.hp,low,h.col,h.row,h.cross,hs,ht,hv]
  unfold g at hm ⊢
  linarith only [hn,hu,hv,hm]

end CondensedFrontier.Lower
