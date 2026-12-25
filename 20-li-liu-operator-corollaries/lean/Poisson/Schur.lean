import Poisson.Bounds
import Poisson.Adaptive
import Poisson.Separate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Poisson.Schur

/-- At the low reflected point the same tail C appears in the budget
    and the multiplier. This identity keeps the tail instead of maximizing it. -/
theorem reflected (u v K L d W D C F : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hD : D ≤ d*v^2-(K-L)*u*v) (hF : F ≤ D+(W-1)*C) :
    F+C ≤ d*v^2+(L-(K-W*C/(u*v)))*u*v := by
  have he : (L-(K-W*C/(u*v)))*u*v = -(K-L)*u*v+W*C := by
    field_simp
    ring
  rw [he]
  linarith

theorem high (u v H L d C : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hH : H ≤ L+d*u/v) :
    C ≤ d*u^2+(L-(H-C/(u*v)))*v*u := by
  have he : (L-(H-C/(u*v)))*v*u = (L-H)*v*u+C := by
    field_simp
    ring
  rw [he]
  have h := mul_le_mul_of_nonneg_right ((sub_le_iff_le_add'.mpr hH :
    H-L ≤ d*u/v) |> (le_div_iff₀ hv).mp) hu.le
  linarith

/-- The variance bound pays the cross term of the constant and mean-zero
    projections. f and g are squared norms and t is twice the mixed term. -/
theorem variance (M L d r f g t : ℝ)
    (hr : 0 ≤ r) (hf : 0 ≤ f) (hg : 0 ≤ g) (hd : 0 ≤ d)
    (hL : M/2 ≤ L) (hc : M^2 ≤ 192*d*(L-M/2))
    (ht : 48*t^2 ≤ M^2*r^2*f*g) :
    t ≤ d*r*f+(L-M/2)*r*g := by
  have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ r^2*f*g by positivity)
  have ho := sub_nonneg.mpr hL
  have hp : 0 ≤ d*r*f+(L-M/2)*r*g := by positivity
  by_contra! bad
  have hs := mul_pos (sub_pos.mpr bad) (show 0 < t+(d*r*f+(L-M/2)*r*g) by linarith)
  nlinarith only [ht,h,hs,sq_nonneg (d*r*f-(L-M/2)*r*g)]

/-- Scalar Schur step at a vertex, including the full centre penalty,
    both child charges, the parent integral and the cross term. -/
theorem node (s r M L k a m d f g I t : ℝ)
    (hr : 0 < r) (hs : r+s = 1) (hf : 0 ≤ f)
    (hi : I ≤ (L-k-d)*r^2+(L-m)*s*r)
    (ht : t ≤ d*r*f+(L-M/2)*r*g) :
    (k-a/2)*r*f + ((s*m+r*a/2)*f+L*s*g) +
      (I/r*f+M*r/2*g+t) ≤ L*(f+g) := by
  have h : I/r ≤ (L-k-d)*r+(L-m)*s := (div_le_iff₀ hr).mpr (by linarith)
  linarith only [ht,mul_le_mul_of_nonneg_right h hf,
    congrArg (fun z => L*z*(f+g)) hs]

/-- The incoming and outgoing Young bounds are integrated against
    the same vertex measure, here represented by arbitrary finite weights. -/
theorem assemble {ι : Type*} (S : Finset ι) (w A B P G : ι → ℝ) (E L : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hv : ∀ i ∈ S, A i + B i + P i ≤ L*G i)
    (he : 2*E ≤ ∑ i ∈ S, w i * (B i + P i)) :
    (∑ i ∈ S, w i * A i) + 2*E ≤ L * ∑ i ∈ S, w i * G i := by
  refine le_trans (add_le_add_right he _) ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  linarith only [mul_le_mul_of_nonneg_left (hv i hi) (hw i hi)]

/-- Moving a trial from band b to B compresses its jumps by b/B.
    Every new allowed edge was already allowed. -/
theorem dilation (b B s t h : ℝ) (hb : 0 < b) (hB : 0 < B) (hw : b*h ≤ B)
    (he : 1 < b/B*s + b/B*t) : h < s+t := by
  rw [← mul_add, div_mul_eq_mul_div] at he
  apply lt_of_mul_lt_mul_left _ hb.le
  linarith only [hw,(lt_div_iff₀ hB).mp he]

theorem necessary (x b B G T T' L : ℝ) (hx : 0 ≤ x)
    (hb : 0 < b) (hg : 0 < G) (hB : B = 2*x/(1+2*x)) (hL : 1 < L)
    (ht : T ≤ T') (h : T' ≤ L*(B/b*G)) (hs : G < b*T) :
    1/(2*(L-1)) < x := by
  have hh : G < L*B*G := calc
    G < b*T := hs
    _ ≤ b*(L*(B/b*G)) := mul_le_mul_of_nonneg_left (ht.trans h) hb.le
    _ = L*B*G := by field_simp
  have h1 : 1 < L*B := lt_of_mul_lt_mul_right (by simpa using hh : 1*G < L*B*G) hg.le
  rw [hB, ← mul_div_assoc] at h1
  apply (div_lt_iff₀ (by linarith : 0 < 2*(L-1))).mpr
  linarith only [(lt_div_iff₀ (by positivity : 0 < 1+2*x)).mp h1]

#print axioms reflected
#print axioms high
#print axioms variance
#print axioms node
#print axioms assemble
#print axioms dilation
#print axioms necessary
end Poisson.Schur
