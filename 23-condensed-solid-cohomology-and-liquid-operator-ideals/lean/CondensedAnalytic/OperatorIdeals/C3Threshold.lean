import CondensedAnalytic.OperatorIdeals.C3Cap

/-! Sharp supporting lines to the diagonal projection test. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.C3
variable {n : ℕ}

theorem half_lower {x y : ℕ → Fin n → ℝ}
    (h : ∀ i j, HasSum (fun k => y k i * x k j) (if i = j then 1 else 0))
    (hs : Summable (fun k => Real.sqrt (price x y k))) :
    2 * (n : ℝ)^2 / (1 + Real.sqrt n) ≤ (∑' k, Real.sqrt (price x y k)) ^ 2 := by
  by_cases hn : 1 ≤ n
  case neg =>
    have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    simp [hz,sq_nonneg]
  let a := (1 + Real.sqrt n) / 2
  have ha : 0 ≤ a := by unfold a; positivity
  have ht (p r : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r)
      (he : 1 - p ≤ r * (1 - p + Real.sqrt ((n : ℝ)-1) * Real.sqrt (p - p^2))) :
      1 ≤ 1*p + a*r := by
    have hm : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hn)
    have hk : 0 ≤ p - p^2 := by nlinarith only [mul_nonneg hp (sub_nonneg.mpr hp')]
    have hl : 1 - p + Real.sqrt ((n:ℝ)-1)*Real.sqrt (p-p^2) ≤ a := by
      have hsq : (1 - 2*p + 2*Real.sqrt ((n:ℝ)-1)*Real.sqrt (p-p^2))^2 ≤
          (Real.sqrt n)^2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _)]
        have h1 := congrArg (fun z => z * (1-2*p)^2) (Real.sq_sqrt hm)
        have h2 := congrArg (fun z => z * (n:ℝ)) (Real.sq_sqrt hk)
        have h3 := congrArg (fun z => z * (Real.sqrt (p-p^2))^2) (Real.sq_sqrt hm)
        nlinarith only [h1,h2,h3,sq_nonneg
          (Real.sqrt ((n:ℝ)-1) * (1-2*p) - 2 * Real.sqrt (p-p^2))]
      have hh := le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
      unfold a
      linarith
    linarith only [he,mul_le_mul_of_nonneg_left hl hr]
  have hp : Summable (price x y) := by
    have hd := hs.mul_of_nonneg hs (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    have hm := hd.comp_injective (show Function.Injective (fun k : ℕ => (k,k)) from
      fun _ _ hxy => (Prod.mk.inj hxy).1)
    exact hm.congr (fun k => Real.mul_self_sqrt (price_nonneg x y k))
  have hl := cap h hp zero_lt_one ht
  have hk (k : ℕ) : min 1 (a * price x y k) ≤ Real.sqrt a * Real.sqrt (price x y k) := by
    rw [← Real.sqrt_mul ha]
    have hm := mul_nonneg ha (price_nonneg x y k)
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hm]
    rcases le_total 1 (a * price x y k) with hle|hle
    · rw [min_eq_left hle,one_pow]; exact hle
    rw [min_eq_right hle,sq]
    exact mul_le_of_le_one_right hm hle
  have hm := (Summable.of_nonneg_of_le (fun k => le_min zero_le_one
    (mul_nonneg ha (price_nonneg x y k))) hk (hs.mul_left (Real.sqrt a))).tsum_le_tsum
    hk (hs.mul_left (Real.sqrt a))
  rw [tsum_mul_left] at hm
  rw [mul_one] at hl
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) (hl.trans hm) 2
  rw [mul_pow,Real.sq_sqrt ha] at hsq
  apply (div_le_iff₀ (by positivity)).mpr
  unfold a at hsq
  linarith only [hsq]

theorem supporting_line {p r s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ht' : t ≤ 1) (ht'' : 2*t ≤ s*(1-t^2))
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r)
    (he : 1-p ≤ r*(1-p + s*Real.sqrt (p-p^2))) :
    t^2*s*(1+t^2) + 2*t*(1+s*t) ≤ s*(1+t^2)^2*p + 2*t*(1+s*t)^2*r := by
  let a := 2*t*(1+s*t)^2
  let b := t^2*s*(1+t^2) + 2*t*(1+s*t)
  let c := s*(1+t^2)^2
  change b ≤ c*p + a*r
  have ha : 0 ≤ a := by unfold a; positivity
  have hc : 0 ≤ c - b := by
    unfold c b
    linarith only [ht'']
  rcases eq_or_lt_of_le hp' with h1|h1
  · rw [h1,mul_one]
    linarith only [hc,mul_nonneg ha hr]
  let u := Real.sqrt (p-p^2) / (1-p)
  have hd : 0 < 1-p := sub_pos.mpr h1
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : 1 + s*u > 0 := by positivity
  have hv : 1 + u^2 > 0 := by positivity
  have hpu : p*(1+u^2) = u^2 := by
    unfold u
    rw [div_pow, Real.sq_sqrt (show 0 ≤ p-p^2 by nlinarith only [mul_nonneg hp hd.le])]
    field_simp
    ring
  have hru : 1 ≤ r*(1+s*u) := by
    rw [← mul_le_mul_iff_left₀ hd,one_mul,mul_assoc]
    unfold u
    rw [add_mul,one_mul,mul_assoc,div_mul_cancel₀ _ hd.ne']
    exact he
  have hpoly : b * ((1+u^2)*(1+s*u)) ≤
      c * u^2 * (1+s*u) + a * (1+u^2) := by
    have hj : 0 ≤ 1+2*s*t-t^2 := by
      nlinarith only [mul_nonneg hs ht,mul_nonneg ht (sub_nonneg.mpr ht')]
    have hh := mul_nonneg (sq_nonneg (u-t))
      (add_nonneg (mul_nonneg (mul_nonneg hc hs) hu) (mul_nonneg hs hj))
    unfold a b c at *
    linarith only [hh]
  apply (mul_le_mul_iff_left₀ (mul_pos hv hu')).mp
  rw [add_mul (c*p),← mul_assoc (c*p),mul_assoc c,hpu]
  apply hpoly.trans
  apply add_le_add_right
  calc
    _ = a * (1+u^2) * 1 := by ring
    _ ≤ a * (1+u^2) * (r*(1+s*u)) :=
      mul_le_mul_of_nonneg_left hru (mul_nonneg ha hv.le)
    _ = _ := by ring

theorem tangent_cap {x y : ℕ → Fin n → ℝ}
    (h : ∀ i j, HasSum (fun k => y k i * x k j) (if i = j then 1 else 0))
    (hs : Summable (price x y)) {s t : ℝ} (hs' : 0 < s)
    (hsq : s = Real.sqrt ((n : ℝ)-1)) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ht'' : 2*t ≤ s*(1-t^2)) :
    n*(t^2*s*(1+t^2) + 2*t*(1+s*t)) ≤
      ∑' k, min (s*(1+t^2)^2) (2*t*(1+s*t)^2 * price x y k) := by
  subst s
  exact cap h hs (by positivity) (fun _ _ => supporting_line hs'.le ht ht' ht'')

end CondensedAnalytic.OperatorIdeals.C3
