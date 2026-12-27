import ThinPrimeBV.PastSixth.Dispersion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ThinPrimeBV.PastSixth.Frequencies

/-- Equality of nearby labels before reducing the fractions. -/
theorem common_label {m n s q : ℤ} (hs : 0 < s) (hq : 0 < q)
    {t e : ℚ} (gap : 2 * e * s * q < 1)
    (hm : |t - m / (s : ℚ)| ≤ e) (hn : |t - n / (q : ℚ)| ≤ e) :
    m*q = n*s := by
  apply Dispersion.frequency_unique
  have ps : (0 : ℚ) < s := by exact_mod_cast hs
  have pq : (0 : ℚ) < q := by exact_mod_cast hq
  have dist : |(m : ℚ)/s - n/q| ≤ 2*e := by
    have f := abs_sub_le ((m : ℚ)/s) t ((n : ℚ)/q)
    rw [abs_sub_comm _ t] at f
    linarith
  have small : |(m : ℚ)*q - n*s| < 1 := by
    have v := mul_le_mul_of_nonneg_right dist (mul_nonneg ps.le pq.le)
    rw [← abs_of_pos (mul_pos ps pq)] at v
    rw [← abs_mul] at v
    have id : ((m : ℚ)/s - n/q)*(s*q) = m*q - n*s := by field_simp
    rw [id, abs_of_pos (mul_pos ps pq)] at v
    linarith
  exact_mod_cast small

/-- Two independent rows determine the lift in each prime component. -/
theorem determine {K : Type} [Field K] {a b c d x y u v : K}
    (det : a*d - b*c ≠ 0) (h : a*x + b*y = a*u + b*v)
    (g : c*x + d*y = c*u + d*v) : x = u ∧ y = v := by
  have p : (a*d-b*c)*(x-u) = 0 := by linear_combination d*h - b*g
  have q : (a*d-b*c)*(y-v) = 0 := by linear_combination a*g - c*h
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left det),
    sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left det)⟩

/-- Three distinct roots would force a vanishing quadratic and linear part. -/
theorem line_intersection {K : Type} [Field K] (a b c x y z : K)
    (h : a*x^2+b*x+c = 0) (k : a*y^2+b*y+c = 0)
    (g : a*z^2+b*z+c = 0) (hn : a ≠ 0 ∨ b ≠ 0) :
    x = y ∨ x = z ∨ y = z := by
  by_contra! bad
  obtain ⟨e,f,i⟩ := bad
  have p : (x-y)*(a*(x+y)+b) = 0 := by linear_combination h - k
  have q : (x-z)*(a*(x+z)+b) = 0 := by linear_combination h - g
  have t := (mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr e)
  have u := (mul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr f)
  have eq : a*(y-z) = 0 := by linear_combination t - u
  have ha := (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr i)
  rw [ha, zero_mul, zero_add] at t
  exact hn.elim (fun hc => hc ha) (fun hc => hc t)

/-- Count lifts by the pairs that determine them, without assigning one
preferred pair to each lift. -/
theorem count_lifts {ι κ : Type} (I : Finset ι) (J : Finset κ)
    (m : ι → κ → ℝ) (L R : ℝ)
    (rows : ∀ i ∈ I, L ≤ ∑ j ∈ J, m i j)
    (cols : ∀ j ∈ J, ∑ i ∈ I, m i j ≤ R) :
    I.card * L ≤ J.card * R := by
  have h := Finset.sum_le_sum rows
  have k := Finset.sum_le_sum cols
  rw [Finset.sum_comm] at h
  simpa only [Finset.sum_const, nsmul_eq_mul] using h.trans k

/-- Congruent norm values give the two signs in the completed correlation. -/
theorem root_signs {K : Type} [Field K] {u v w d : K} (hd : d ≠ 0)
    (a : u^2 + d*v^2 = u^2 + d*w^2) : v = w ∨ v = -w := by
  have h : d * ((v-w)*(v+w)) = 0 := by linear_combination a
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd) with g | g
  · exact Or.inl (sub_eq_zero.mp g)
  exact Or.inr (eq_neg_of_add_eq_zero_left g)

theorem circle_spacing (x y a b D : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    a*b*((x/a-y/b)^2+D*(1/a-1/b)^2) =
    b*((x^2+D)/a) + a*((y^2+D)/b) - 2*(x*y+D) := by
  field_simp
  ring

end ThinPrimeBV.PastSixth.Frequencies
