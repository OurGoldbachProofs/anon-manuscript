import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ThinPrimeBV.Directions

/-- Two windows need only agree where both reduced fractions are defined. -/
theorem overlap (P Q U V : Polynomial ℚ) (S : Finset ℚ) (y : ℚ → ℚ) (n : ℕ)
    (hp : P.natDegree ≤ n) (hq : Q.natDegree < n)
    (hu : U.natDegree ≤ n) (hv : V.natDegree < n) (hc : 2*n ≤ S.card)
    (a : ∀ x ∈ S, P.eval x = y x * Q.eval x)
    (b : ∀ x ∈ S, U.eval x = y x * V.eval x) : P*V = U*Q := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq' _ _ S
  · intro x hx
    rw [Polynomial.eval_mul, Polynomial.eval_mul, a x hx, b x hx]
    ring
  · have h₁ := Polynomial.natDegree_mul_le (p := P) (q := V)
    have h₂ := Polynomial.natDegree_mul_le (p := U) (q := Q)
    omega

theorem doubled (P Q U V : Polynomial ℚ) (S : Finset ℚ) (y : ℚ → ℚ) (n : ℕ)
    (hp : P.natDegree ≤ n) (hq : Q.natDegree < n)
    (hu : U.natDegree ≤ n) (hv : V.natDegree < n) (hc : 2*n ≤ S.card)
    (a : ∀ x ∈ S, P.eval (2*x) = y x * Q.eval (2*x))
    (b : ∀ x ∈ S, U.eval x = y x * V.eval x) (x : ℚ) :
    P.eval (2*x) * V.eval x = U.eval x * Q.eval (2*x) := by
  let D : Polynomial ℚ := Polynomial.C 2 * Polynomial.X
  have hd : D.natDegree = 1 := by simp [D]
  have he : ∀ t : ℚ, D.eval t = 2*t := by intro t; simp [D]
  have e := overlap (P.comp D) (Q.comp D) U V S y n
    (by simpa [Polynomial.natDegree_comp, hd] using hp)
    (by simpa [Polynomial.natDegree_comp, hd] using hq) hu hv hc
    (by intro t ht; simpa [Polynomial.eval_comp, he] using a t ht) b
  simpa only [Polynomial.eval_mul, Polynomial.eval_comp, he] using
    congrArg (Polynomial.eval x) e

theorem dyadic_glue (f : ℕ → ℚ → ℚ)
    (step : ∀ i t, f (i+1) t = f i (2*t)) (n : ℕ) (t : ℚ) :
    f n t = f 0 (2^n*t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih => rw [step, ih, pow_succ, mul_assoc]

theorem content_at_origin (a b g k : ℤ) (h : IsCoprime a b)
    (x : k ∣ g*a) (y : k ∣ g*b) : k ∣ g := by
  obtain ⟨u,v,e⟩ := h
  have h₁ := dvd_add (dvd_mul_of_dvd_right x u) (dvd_mul_of_dvd_right y v)
  convert h₁ using 1
  linear_combination -g * e

theorem denominator_separation (a b c d : ℤ) (h : |a*d-c*b| < 1) :
    a*d = c*b := by
  rw [abs_lt] at h
  omega

theorem direction_line (r s d a b x y i j : ℤ)
    (ha : r*a+s*b=d*i) (hx : r*x+s*y=d*j) (h : IsCoprime r s) :
    d ∣ a*y-b*x := by
  obtain ⟨u,v,eq⟩ := h
  refine ⟨u*(i*y-j*b)+v*(a*j-x*i), ?_⟩
  linear_combination (u*y-v*x)*ha + (v*a-u*b)*hx - (a*y-b*x)*eq

theorem transfer_line (r s d a b x y i j m n l : ℤ)
    (ha : r*a+s*b=d*i) (hx : r*x+s*y=d*j) (h : m*r+n*s+l*d=1) :
    d ∣ a*y-b*x := by
  refine ⟨m*(i*y-j*b)+n*(a*j-x*i)+l*(a*y-b*x), ?_⟩
  linear_combination (m*y-n*x)*ha + (n*a-m*b)*hx - (a*y-b*x)*h

/-- Choice of a shared residue fiber with many ordered pairs. -/
theorem dense_fiber {ι : Type} (S : Finset ι) (w e : ι → ℚ) (L : ℚ)
    (h : L * ∑ i ∈ S, w i < ∑ i ∈ S, e i)
    (cap : ∀ i ∈ S, e i ≤ w i ^ 2) (hw : ∀ i ∈ S, 0 ≤ w i) (hl : 0 ≤ L) :
    ∃ i ∈ S, L^2 < e i := by
  rw [Finset.mul_sum] at h
  have ex : ∃ i ∈ S, L*w i < e i := by
    by_contra! bad
    exact (not_le.mpr h) (Finset.sum_le_sum bad)
  obtain ⟨i,hi,hg⟩ := ex
  have lt : L < w i := by
    by_contra! neg
    have := mul_le_mul_of_nonneg_right neg (hw i hi)
    nlinarith only [this, cap i hi, hg]
  exact ⟨i, hi, by nlinarith only [mul_le_mul_of_nonneg_left lt.le hl, hg]⟩

/-- The two solutions in the orthogonal coordinate differ only by sign. -/
theorem circle_difference {K : Type} [Field K] (x y u v a b : K)
    (h : x^2+y^2=u^2+v^2)
    (g : (x+a)^2+(y+b)^2=(u+a)^2+(v+b)^2)
    (hc : (2 : K) ≠ 0) :
    a*x+b*y=a*u+b*v ∧
    (a*y-b*x=a*v-b*u ∨ a*y-b*x= -(a*v-b*u)) := by
  have e : a*x+b*y=a*u+b*v := by
    apply mul_left_cancel₀ hc
    linear_combination g-h
  refine ⟨e, ?_⟩
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  linear_combination (a^2+b^2)*h - (a*x+b*y+a*u+b*v)*e

theorem conic_identity (s t a : ℚ) (hs : s ≠ 0) :
    (s^2+s*t-a)^2-4*s^3*t = s^2*((t-s-a/s)^2-4*a) := by
  field_simp
  ring

theorem multiplier (x : ℝ) (hx : x^2 = 2) :
    4 + 2*x = (2 + 2*x)*x ∧ 2+2*x = (2+2*x)*1 ∧
    (2+2*x)^2 + 2 = 14+8*x := by
  exact ⟨by nlinarith only [hx], by ring, by nlinarith only [hx]⟩

theorem centering (u v p q : ℚ) :
    u*v-p*q = (u-p)*q + p*(v-q) + (u-p)*(v-q) := by ring

theorem grouped_cost (r c a b : ℚ) (hr : r ≠ 0) (hc : c ≠ 0) (hb : b ≠ 0) :
    r^3*(c*r)^2*(a/(c*r*b))^2*(b/r)^4 = a^2*b^2/r := by
  field_simp

end ThinPrimeBV.Directions
