import AlgebraicLifting.Core.F64Fourier

/-! A sparse description of both rows, with the second obtained by swapping
the variables. The functions `value` and `power` specify every coefficient
and exponent of the two multivariate polynomials. -/

noncomputable section
namespace AlgebraicLifting.Core.F64

abbrev Tail := Fin 3 × Label
abbrev Terms := Option Tail

def tailX (i : Tail) := 21 * i.2.1.val + if i.1 = 1 then 2 else 0
def tailY (i : Tail) := 21 * i.2.2.val + if i.1 = 2 then 2 else 0

def tailValue (i : Tail) :=
  if i.1 = 0 then t * coeff g (g ^ 3) i.2
  else if i.1 = 1 then t ^ 3 * coeff g⁻¹ (g ^ 3)⁻¹ i.2
  else 1 * coeff cross₁ cross₂ i.2

def ex : Terms → ℕ
  | none => 1
  | some i => tailX i

def ey : Terms → ℕ
  | none => 0
  | some i => tailY i

def value : Terms → K
  | none => 1
  | some i => tailValue i

theorem value_ne (i : Terms) : value i ≠ 0 := by
  have ht : t ≠ 0 := pow_ne_zero _ gn
  cases i with
  | none => exact one_ne_zero
  | some i =>
    rw [value, tailValue]
    split
    · exact mul_ne_zero ht (coeff_const _)
    split
    · exact mul_ne_zero (pow_ne_zero _ ht) (coeff_diag _)
    · exact mul_ne_zero one_ne_zero (coeff_cross _)

def row (x y : K) := x + ∑ i : Tail, tailValue i * x ^ tailX i * y ^ tailY i

theorem row_eval (x y : K) (j k : Fin 3) (hx : x ^ 21 = tag j) (hy : y ^ 21 = tag k) :
    row x y = scale j k * eqn (x / scale j k) (y / scale k j) := by
  rw [row, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [tailX, tailY, tailValue, Fin.zero_ne_one, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  rw [bivariate _ _ x y t 0 0 j k hx hy, bivariate _ _ x y (t ^ 3) 2 0 j k hx hy,
    bivariate _ _ x y 1 0 2 j k hx hy, cross_eval, inv_pow, inv_pow, ← mul_inv]
  change x + (t * scale j k * x ^ 0 * y ^ 0 + t ^ 3 * (scale j k)⁻¹ * x ^ 2 * y ^ 0 +
    1 * (scale j k / scale k j ^ 2) * x ^ 0 * y ^ 2) = _
  have hd := scale_ne j k
  have he := scale_ne k j
  unfold eqn
  field_simp
  ring

def power (a b : Fin 2) (i : Terms) :=
  Finsupp.single a (ex i) + Finsupp.single b (ey i)

def poly (a b : Fin 2) : MvPolynomial (Fin 2) K :=
  ∑ i : Terms, MvPolynomial.monomial (power a b i) (value i)

theorem poly_eval (a b : Fin 2) (x : Fin 2 → K) :
    MvPolynomial.eval x (poly a b) = row (x a) (x b) := by
  have h (i : Terms) : MvPolynomial.eval x (MvPolynomial.monomial (power a b i) (value i)) =
      value i * x a ^ ex i * x b ^ ey i := by
    rw [MvPolynomial.eval_monomial, power,
      Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), mul_assoc]
  rw [poly, map_sum, Fintype.sum_option]
  simp only [h]
  simp only [value, ex, ey, pow_one, one_mul, pow_zero, mul_one, row]

theorem power_inj (a b : Fin 2) (hab : a ≠ b) : Function.Injective (power a b) := by
  have h : ∀ i j : Terms, ex i = ex j → ey i = ey j → i = j := by decide +kernel
  intro i j he
  exact h i j (by simpa [power, Finsupp.single_apply, hab.symm] using DFunLike.congr_fun he a)
    (by simpa [power, Finsupp.single_apply, hab] using DFunLike.congr_fun he b)

theorem poly_support (a b : Fin 2) (hab : a ≠ b) :
    (poly a b).support = Finset.univ.image (power a b) := by
  ext e
  rw [MvPolynomial.mem_support_iff, poly, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · contrapose!
    intro hn
    exact Finset.sum_eq_zero (fun i _ => ite_eq_right (hn i))
  rintro ⟨j, rfl⟩
  simpa only [(power_inj a b hab).eq_iff, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] using value_ne j

theorem terms (a b : Fin 2) (hab : a ≠ b) : (poly a b).support.card = 28 := by
  rw [poly_support a b hab, Finset.card_image_of_injective _ (power_inj a b hab)]
  simp [Terms, Tail, Label]

theorem hull_bounds : ∀ i : Terms, ex i ≤ 44 ∧ ey i ≤ 44 ∧ ex i + ey i ≤ 86 := by
  decide +kernel

theorem hull_vertices : ∀ p ∈ ([(0, 0), (44, 0), (44, 42), (42, 44), (0, 44)] : List (ℕ × ℕ)),
    ∃ i : Terms, (ex i, ey i) = p := by decide +kernel

theorem total_degree (a b : Fin 2) (hab : a ≠ b) : (poly a b).totalDegree = 86 := by
  have h (i : Terms) : Finsupp.degree (power a b i) = ex i + ey i := by
    rw [power, map_add, Finsupp.degree_single, Finsupp.degree_single]
  rw [MvPolynomial.totalDegree, poly_support a b hab]
  apply le_antisymm
  · apply Finset.sup_le
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    change Finsupp.degree (power a b i) ≤ 86
    rw [h]
    exact (hull_bounds i).2.2
  let i : Terms := some (1, 2, 2)
  have he := Finset.le_sup (f := Finsupp.degree)
    (Finset.mem_image_of_mem (power a b) (Finset.mem_univ i))
  rw [h] at he
  exact he

theorem bezout_product : (poly 0 1).totalDegree * (poly 1 0).totalDegree = 7396 := by
  rw [total_degree 0 1 (by decide), total_degree 1 0 (by decide)]

/-- Twice the area of the pentagon: the square with the upper right
triangle removed. Equivalently, the box plus twice the standard simplex. -/
theorem mixed_area : 2 * 44 ^ 2 - 2 ^ 2 = 2 * (42 ^ 2 + 4 * 42 + 2) ∧
    2 * (42 ^ 2 + 4 * 42 + 2) = 3868 := by decide

theorem pullback_support : ∀ i : Tail,
    (3 * tailX i % 63, 3 * tailY i % 63) ∈ [(0, 0), (6, 0), (0, 6)] := by
  decide +kernel

end AlgebraicLifting.Core.F64
