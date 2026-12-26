import CondensedFrontier.LowerPair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price

variable {x y : Data} {c d f u v n : ℝ}

/-- When one term has absorbed nearly the whole first row, its share of
the first column is controlled by its total mass and the overlap. -/
lemma narrow (h : Pair x y c d f u v n) (hr : 3+2*c < x.r) :
    x.s ≤ 1+x.e/2+7*f/2+7*u/12 := by
  have hb : x.e+y.e+8*f+u+v ≤ 3/2 := by
    linarith only [budget h,h.fc,h.fd]
  have ha : 7/3+2*x.e/3+y.e/2 ≤ 4 := by
    linarith only [hb,h.hu,h.hv,h.hf,x.he,y.he]
  have he : (1+2*f)*(7/3+2*x.e/3+y.e/2) + v ≤ 4 := by
    linarith only [hb,h.hu,x.he,y.he,mul_le_mul_of_nonneg_left ha h.hf]
  have hk : 3*x.s ≤ (4+2*x.e)*(1+2*f) := by
    have hp := mul_le_mul_of_nonneg_left
      (show x.p ≤ 1+2*f by linarith only [h.sum,y.hp])
      (show 0 ≤ 4+2*x.e by linarith only [x.he])
    linarith only [hp,x.rel,mul_le_mul_of_nonneg_right
      (show 3 ≤ x.r by linarith only [hr,h.hc]) x.hs]
  have hy : (4+2*y.e)*(1+2*f) ≤ 4*y.s := by
    linarith only [hk,he,h.col,h.hd]
  have hyp : y.r*(1+2*f) ≤ 4*y.p := by
    apply le_of_mul_le_mul_left _ (show 0 < 4+2*y.e by linarith only [y.he])
    linarith only [y.rel,mul_le_mul_of_nonneg_left hy y.hr]
  have hp : 4*x.p ≤ (x.r+u)*(1+2*f) := by
    linarith only [hyp,h.sum,
      mul_le_mul_of_nonneg_right (by linarith only [h.row,h.hc] : 4-y.r ≤ x.r+u)
        (show 0 ≤ 1+2*f by linarith only [h.hf])]
  have hm := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ 4+2*x.e by linarith only [x.he])
  have ht : 3*(4*x.s-(4+2*x.e)*(1+2*f)) ≤ 7*u := by
    by_contra! ht
    have ht' : 0 ≤ 4*x.s-(4+2*x.e)*(1+2*f) := by linarith only [ht,h.hu]
    linarith only [hm,x.rel,mul_le_mul_of_nonneg_right
      (show 3 ≤ x.r by linarith only [hr,h.hc]) ht',ht,
      mul_le_mul_of_nonneg_right (product_bound h) h.hu]
  linarith only [ht,mul_le_mul_of_nonneg_right
    (show x.e ≤ 3/2 by linarith only [hb,h.hu,h.hv,h.hf,y.he]) h.hf]

lemma single_side (h : Pair x y c d f u v n)
    (hr : 3+2*c < x.r) (ks : y.s ≤ 2+y.e+4*d) :
    good x y u v n := by
  have low := h.low
  unfold g at low
  have ha := narrow h hr
  have ht : x.e/2 + 2*c + f/2 + 5*u/12 ≤ n+u+v-1 := by
    linarith only [low,ha,h.col,ks,h.hc,h.hd,h.hf]
  have hn : 1 ≤ n+u+v := by linarith only [ht,x.he,h.hc,h.hf,h.hu]
  refine ⟨hn,?_,?_⟩
  · unfold bill charge base g
    linarith only [ht,x.he,h.hc,h.hf,h.hu,h.fc,ha,y.hr,h.hu,h.row,h.sum,y.hp]
  · have hu : y.r ≤ 1 := by linarith only [hr,h.row,h.hu]
    have hp : 4*y.p ≤ y.s := by
      linarith only [mul_nonneg y.he y.hp,y.rel,mul_le_mul_of_nonneg_right hu y.hs]
    unfold bill charge base g
    linarith only [hn,low,x.he,y.he,h.hc,h.hd,h.hf,h.hu,h.hv,hu,ks,hp]

def active (e r c : ℝ) := 3+2*c < r ∧ 4+2*c-r ≤ e+2*c

def divides (e r c : ℝ) := r ≤ 2+e+4*c ∨ active e r c

lemma dominant (h : Pair x y c d f u v n) (hr : active x.e x.r c)
    (hs : divides y.e y.s d) : good x y u v n := by
  rcases hs with hs|hs
  · exact single_side h hr.1 hs
  · obtain ⟨hn,ha⟩ := opposite h hr.2 hs.1 hs.2
    have hb := (opposite (turn (swap h)) hs.2 hr.1 hr.2).2
    refine ⟨hn,ha,?_⟩
    simpa only [bill,flip,charge,add_comm y.s y.r,add_assoc n,add_comm v u] using hb

theorem pair_bound (h : Pair x y c d f u v n)
    (hr : divides x.e x.r c) (hs : divides x.e x.s d)
    (kr : divides y.e y.r c) (ks : divides y.e y.s d) :
    good x y u v n := by
  rcases hr with hr|hr
  · rcases kr with kr|kr
    · rcases hs with hs|hs
      · rcases ks with ks|ks
        · exact (impossible h hr kr hs ks).elim
        · exact turn_good (swap_good (dominant (swap (turn h)) ks (.inl hr)))
      · exact turn_good (dominant (turn h) hs (.inl kr))
    · exact swap_good (dominant (swap h) kr hs)
  · exact dominant h hr ks

end CondensedFrontier.Lower
