import AlgebraicLifting.Core.F64System

/-! Two three-point Fourier transforms recover the label-dependent coefficients.
The geometric sums have no normalization factor in characteristic two. -/

noncomputable section
namespace AlgebraicLifting.Core.F64

def ω := g ^ 21

theorem primω : IsPrimitiveRoot ω 3 := primitive.pow (by decide) (by decide : 63 = 21 * 3)

def tag (j : Fin 3) := ω ^ j.val

theorem tag_inj : Function.Injective tag := fun i j e =>
  Fin.ext (primω.pow_inj i.isLt j.isLt e)

theorem tag_pow (j : Fin 3) : tag j ^ 3 = 1 := by
  rw [tag, pow_right_comm, primω.pow_eq_one, one_pow]

theorem tag_ne (j : Fin 3) : tag j ≠ 0 :=
  pow_ne_zero _ (primω.ne_zero (by decide))

theorem label_exists (x : K) (hx : x ≠ 0) : ∃ j, x ^ 21 = tag j := by
  have h : (x ^ 21) ^ 3 = 1 := by
    rw [← pow_mul, show 21 * 3 = Fintype.card K - 1 by rw [card]]
    exact FiniteField.pow_card_sub_one_eq_one _ hx
  obtain ⟨i, hi, he⟩ := primω.eq_pow_of_pow_eq_one h
  exact ⟨⟨i, hi⟩, he.symm⟩

def scale (j k : Fin 3) := g ^ j.val * (g ^ 3) ^ k.val

theorem scale_ne (j k : Fin 3) : scale j k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ gn) (pow_ne_zero _ (pow_ne_zero _ gn))

theorem scale_tag (j k : Fin 3) : scale j k ^ 21 = tag j := by
  rw [scale, mul_pow, pow_right_comm g, pow_right_comm (g ^ 3), ← pow_mul g 3,
    show 3 * 21 = 63 by rfl, g63, one_pow, mul_one]
  rfl

def geom (x : K) := ∑ j : Fin 3, x ^ j.val

theorem geom_mul (x : K) : geom x * (x - 1) = x ^ 3 - 1 := by
  simpa only [geom, Finset.sum_range] using geom_sum_mul x 3

theorem geom_one : geom 1 = 1 := by
  simp only [geom, Fin.sum_univ_three, one_pow, CharTwo.add_self_eq_zero, zero_add]

theorem geom_tag (j k : Fin 3) : geom (tag j / tag k) = if k = j then 1 else 0 := by
  by_cases h : k = j
  · rw [h, div_self (tag_ne _), geom_one, ite_eq_left rfl]
  rw [ite_eq_right h]
  have hh := geom_mul (tag j / tag k)
  rw [div_pow, tag_pow, tag_pow, div_one, sub_self] at hh
  exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr
    (fun e => h (tag_inj ((div_eq_one_iff_eq (tag_ne _)).mp e).symm)))

def dft (a : K) (u : Fin 3) := geom (a / tag u)

theorem dft_ne (a : K) (ha : a ^ 3 ≠ 1) (u : Fin 3) : dft a u ≠ 0 := by
  intro h
  have e := geom_mul (a / tag u)
  unfold dft at h
  rw [h, zero_mul, div_pow, tag_pow, div_one] at e
  exact ha (sub_eq_zero.mp e.symm)

theorem fourier (a x : K) (j : Fin 3) (hx : x ^ 21 = tag j) :
    ∑ u : Fin 3, dft a u * x ^ (21 * u.val) = a ^ j.val := by
  simp only [dft, geom, pow_mul x 21, hx, Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (k : Fin 3) : (∑ u : Fin 3, (a / tag u) ^ k.val * tag j ^ u.val) =
      a ^ k.val * geom (tag j / tag k) := by
    unfold geom
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [div_pow, div_pow, show tag u ^ k.val = tag k ^ u.val from pow_right_comm ω _ _]
    ring
  simp [he, geom_tag]

abbrev Label := Fin 3 × Fin 3

def coeff (a b : K) (u : Label) := dft a u.1 * dft b u.2

theorem coeff_ne (a b : K) (ha : a ^ 3 ≠ 1) (hb : b ^ 3 ≠ 1) (u : Label) :
    coeff a b u ≠ 0 := mul_ne_zero (dft_ne _ ha _) (dft_ne _ hb _)

theorem bivariate (a b x y l : K) (dx dy : ℕ) (j k : Fin 3)
    (hx : x ^ 21 = tag j) (hy : y ^ 21 = tag k) :
    (∑ u : Label, l * coeff a b u * x ^ (21 * u.1.val + dx) * y ^ (21 * u.2.val + dy)) =
      l * (a ^ j.val * b ^ k.val) * x ^ dx * y ^ dy := by
  rw [← fourier a x j hx, ← fourier b y k hy, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum, coeff]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [pow_add, pow_add]
  ring

/-- The two scales in the cross coefficient are the Fourier bases of
the ratio of one representative to the square of the other. -/
def cross₁ : K := g / (g ^ 3) ^ 2
def cross₂ : K := g ^ 3 / g ^ 2

theorem cross_eval (j k : Fin 3) :
    cross₁ ^ j.val * cross₂ ^ k.val = scale j k / scale k j ^ 2 := by
  rw [cross₁, cross₂, div_pow, div_pow, scale, scale, mul_pow, pow_right_comm g 2,
    pow_right_comm (g ^ 3) 2]
  ring

theorem coeff_const (u : Label) : coeff g (g ^ 3) u ≠ 0 := by
  apply coeff_ne
  · exact primitive.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  · rw [← pow_mul]
    exact primitive.pow_ne_one_of_pos_of_lt (by decide) (by decide)

theorem coeff_diag (u : Label) : coeff g⁻¹ (g ^ 3)⁻¹ u ≠ 0 := by
  apply coeff_ne
  · rw [inv_pow, Ne, inv_eq_one]
    exact primitive.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  · rw [inv_pow, Ne, inv_eq_one, ← pow_mul]
    exact primitive.pow_ne_one_of_pos_of_lt (by decide) (by decide)

theorem coeff_cross (u : Label) : coeff cross₁ cross₂ u ≠ 0 := by
  apply coeff_ne
  · rw [cross₁, div_pow, ← pow_mul, ← pow_mul, Ne,
      div_eq_one_iff_eq (pow_ne_zero _ gn)]
    exact fun h => (by decide : 3 ≠ 3 * (2 * 3))
      (primitive.pow_inj (by decide) (by decide) h)
  · rw [cross₂, div_pow, ← pow_mul, ← pow_mul, Ne, div_eq_one_iff_eq (pow_ne_zero _ gn)]
    exact fun h => (by decide : 3 * 3 ≠ 2 * 3)
      (primitive.pow_inj (by decide) (by decide) h)

end AlgebraicLifting.Core.F64
