import TwistCompatibility.Genus2.MumfordV6.Scalar

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Quadratic

open Polynomial PadicGeneral PadicGeneral.Mumford Elliptic.Odd PadicGeneral.Sampling
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {k a e b s : ℚ_[p]} {x y z u : Ext k}

def Related (x y : Ext k) : Prop := ∃ w : Ext k, y = x*w^2

theorem Related.trans (h : Related x y) (g : Related y z) : Related x z := by
  obtain ⟨w,rfl⟩ := h
  obtain ⟨v,rfl⟩ := g
  exact ⟨w*v,by rw [mul_pow,mul_assoc]⟩

theorem Related.symm (hk : ¬ IsSquare k) (h : Related x y) (hy : y.norm ≠ 0) :
    Related y x := by
  have : Fact (¬ IsSquare k) := ⟨hk⟩
  obtain ⟨w,rfl⟩ := h
  have hw : w ≠ 0 := by intro he; simp [he] at hy
  exact ⟨w⁻¹,by rw [mul_assoc,← mul_pow,mul_inv_cancel₀ hw,one_pow,mul_one]⟩

theorem Related.same (h : Related x y) (hy : y.norm ≠ 0) : cl y.norm = cl x.norm := by
  obtain ⟨w,rfl⟩ := h
  rw [map_mul,map_pow] at hy ⊢
  rw [cl_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy),
    cl_square (right_ne_zero_of_mul hy) (IsSquare.sq _),add_zero]

theorem related_shift (hp : p ≠ 2) (hk : ¬ IsSquare k) (h : Related x y)
    (hz : (x+u).norm ≠ 0)
    (hu : (‖u.norm‖ < ‖x.norm‖ ∧ ‖u.norm‖ < ‖y.norm‖) ∨
      (‖x.norm‖ < ‖u.norm‖ ∧ ‖y.norm‖ < ‖u.norm‖)) :
    Related (x+u) (y+u) := by
  have shift {a b : Ext k} (h : ‖b.norm‖ < ‖a.norm‖) : Related a (a+b) :=
    (same_class hp hk (x := a) (y := a+b) (by rw [add_sub_cancel_left]; exact h)).1
  rcases hu with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ((shift h₁).symm hk hz).trans (h.trans (shift h₂))
  have h₃ : Related u (x+u) := by rw [add_comm]; exact shift h₁
  have h₄ : Related u (y+u) := by rw [add_comm]; exact shift h₂
  exact (h₃.symm hk hz).trans h₄

theorem scale_shift (a b s : ℚ_[p]) (k : ℚ_[p]) :
    Related (abscissa a k-algebraMap ℚ_[p] _ b)
      ((⟨b+s^2*(a-b),s^2⟩ : Ext k)-algebraMap ℚ_[p] _ b) := by
  refine ⟨⟨s,0⟩,?_⟩
  rw [pow_two (⟨s,0⟩ : Ext k)]
  apply QuadraticAlgebra.ext
  · change b+s^2*(a-b)-b = (a-b)*(s*s+k*0*0)+k*(1-0)*(s*0+0*s+0*0*0)
    ring
  change s^2-0 = (a-b)*(s*0+0*s+0*0*0)+(1-0)*(s*s+k*0*0)+0*(1-0)*(s*0+0*s+0*0*0)
  ring

theorem scaled_radius (hp : p ≠ 2) (hk : ¬ IsSquare k)
    (h : ‖a-b‖^2 ≤ ‖k‖) (s : ℚ_[p]) :
    ‖((⟨b+s^2*(a-b),s^2⟩ : Ext k)-algebraMap ℚ_[p] _ b).norm‖ = ‖k*(s^2)^2‖ := by
  rw [norm_exact hp hk]
  change max (‖b+s^2*(a-b)-b‖^2) (‖k‖*‖s^2-0‖^2) = _
  rw [sub_zero,add_sub_cancel_left,norm_mul,norm_mul,mul_pow,norm_pow (s^2)]
  apply max_eq_right
  rw [mul_comm (‖s^2‖^2)]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem related_point (hx : IsSquare (aeval x (polynomial r e))) (hy : y.im ≠ 0)
    (hk : ¬ IsSquare k)
    (h : ∀ j, Related (x-algebraMap ℚ_[p] _ (r j)) (y-algebraMap ℚ_[p] _ (r j))) :
    IsSquare (aeval y (polynomial r e)) ∧ vector r y = vector r x := by
  refine ⟨?_,funext fun i => (h i).same (offset_ne hk hy _)⟩
  choose w hw using fun j => show ∃ v, y-algebraMap ℚ_[p] _ (r j) =
    (x-algebraMap ℚ_[p] _ (r j))*v^2 from h j
  obtain ⟨u,hu⟩ := hx
  refine ⟨u*(∏ i, w i),?_⟩
  rw [mul_mul_mul_comm,← hu]
  simp only [polynomial,map_mul,map_prod,map_sub,aeval_C,aeval_X,hw,
    Finset.prod_mul_distrib,mul_assoc,pow_two]

theorem rescale (hp : p ≠ 2) (he : e ≠ 0) (hk : ¬ IsSquare k)
    (h : ∃ v, Reduced r e (poly a k) v) (b : ℚ_[p])
    (hb : ‖a-b‖^2 ≤ ‖k‖) (hs : s ≠ 0)
    (hg : ∀ j, (‖b-r j‖^2 < ‖k‖ ∧ ‖b-r j‖^2 < ‖k*(s^2)^2‖) ∨
      (‖k‖ < ‖b-r j‖^2 ∧ ‖k*(s^2)^2‖ < ‖b-r j‖^2)) :
    (∃ v, Reduced r e (poly (b+s^2*(a-b)) (k*(s^2)^2)) v) ∧
    descent r e (poly (b+s^2*(a-b)) (k*(s^2)^2)) = descent r e (poly a k) := by
  let x := abscissa a k
  let y : Ext k := ⟨b+s^2*(a-b),s^2⟩
  have hx : x.im ≠ 0 := one_ne_zero
  have hy : y.im ≠ 0 := pow_ne_zero _ hs
  have hc : ‖(x-algebraMap ℚ_[p] _ b).norm‖ = ‖k‖ := by
    rw [norm_exact hp hk]
    change max (‖a-b‖^2) (‖k‖*‖(1:ℚ_[p])-0‖^2) = _
    simp [max_eq_right hb]
  have hd : ‖(y-algebraMap ℚ_[p] _ b).norm‖ = ‖k*(s^2)^2‖ := scaled_radius hp hk hb s
  have h₁ : IsSquare (aeval x (polynomial r e)) := by
    apply (hit_iff hx).mpr
    simpa [x,abscissa] using h
  have h₂ (j : Fin 5) : Related (x-algebraMap ℚ_[p] _ (r j)) (y-algebraMap ℚ_[p] _ (r j)) := by
    have add (z : Ext k) : z-algebraMap ℚ_[p] _ (r j) =
        (z-algebraMap ℚ_[p] _ b)+algebraMap ℚ_[p] _ (b-r j) := by rw [map_sub]; ring
    rw [add x,add y]
    apply related_shift hp hk (scale_shift a b s k)
    · rw [← add x]
      exact offset_ne hk hx _
    rw [QuadraticAlgebra.norm_algebraMap,norm_pow,hc,hd]
    exact hg j
  obtain ⟨ha,hv⟩ := related_point h₁ hy hk h₂
  exact ⟨(hit_iff hy).mp ha,(center_descent he hk hy).trans
    (hv.trans (abscissa_descent he hk).symm)⟩

end TwistCompatibility.Genus2.MumfordV6.Quadratic
