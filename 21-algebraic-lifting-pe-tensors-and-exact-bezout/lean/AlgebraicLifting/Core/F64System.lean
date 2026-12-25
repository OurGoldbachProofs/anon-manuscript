import AlgebraicLifting.Core.F64Field

/-! Coordinates of the affine Frobenius system and its single-label obstruction. -/

noncomputable section
namespace AlgebraicLifting.Core.F64

theorem primitive : IsPrimitiveRoot g 63 := IsPrimitiveRoot.iff_orderOf.mpr order

def t : K := g ^ 9

theorem t3 : t ^ 3 = t ^ 2 + 1 := by
  unfold t
  rw [show 9 = 8 + 1 by rfl, pow_add, pow_one, g8]
  have := rel
  grind

theorem t7 : t ^ 7 = 1 := by unfold t; rw [← pow_mul]; exact g63

theorem t8 : t ^ 8 = t := by rw [pow_succ, t7, one_mul]

theorem gTrace : g ^ 8 + g = t ^ 3 := by
  unfold t
  rw [show 9 = 8 + 1 by rfl, pow_add, pow_one, g8]
  have := rel
  grind

def B : Matrix (Fin 2) (Fin 2) K := !![1, t; t, 1]

def r₀ : Fin 2 → K := ![t^2, t^2]

theorem invB : B.det * t ^ 4 = 1 := by
  rw [Matrix.det_fin_two]
  change (1 * 1 - t * t) * t ^ 4 = 1
  have := t3
  grind

/-- First coordinate of the residual. Swap the arguments for the second. -/
def eqn (x y : K) := x + t ^ 3 * x ^ 2 + y ^ 2 + t

def bit (u : Bool) : K := if u then 1 else 0

/-- The two coordinates are obtained by interchanging the bits. -/
def coord (u v : Bool) := t ^ 2 + bit u + t * bit v

theorem coord_matrix (u v : Bool) :
    ![coord u v, coord v u] = r₀ + B.mulVec ![bit u, bit v] := by
  ext i
  fin_cases i <;> simp [coord, r₀, B] <;> ring

def param (x y : K) := t ^ 4 * (x + t ^ 2 + t * (y + t ^ 2))

theorem param_eq (x y : K) :
    param x y + param x y ^ 2 = t ^ 4 * (eqn x y + t * eqn y x) := by
  unfold param eqn
  have := t3
  grind

theorem param_coord (u v : Bool) : param (coord u v) (coord v u) = bit u := by
  unfold param coord
  have := t3
  grind

theorem param_inv (x y : K) : x = t ^ 2 + param x y + t * param y x := by
  unfold param
  have := t3
  grind

theorem bit_sq (u : Bool) : bit u ^ 2 = bit u := by cases u <;> simp [bit]

theorem coord_eqn (u v : Bool) : eqn (coord u v) (coord v u) = 0 := by
  unfold eqn coord
  have := t3
  have := bit_sq u
  have := bit_sq v
  grind

theorem coord_ne (u v : Bool) : coord u v ≠ 0 := by
  have := t3
  cases u <;> cases v <;> simp only [coord, bit, Bool.false_eq_true, ↓reduceIte] <;> grind

theorem coord_pow (u v : Bool) : coord u v ^ 21 = 1 := by
  have h : coord u v ^ 8 = coord u v := by
    unfold coord
    rw [show 8 = 2 ^ 3 by rfl, add_pow_char_pow, add_pow_char_pow, mul_pow,
      pow_right_comm, show 2 ^ 3 = 8 by rfl, t8]
    cases u <;> cases v <;> simp [bit]
  have h' : coord u v ^ 7 = 1 := mul_right_cancel₀ (coord_ne u v)
    (by rw [← pow_succ, h, one_mul])
  rw [show 21 = 7 * 3 by rfl, pow_mul, h', one_pow]

theorem exists_bit (x : K) (hx : x + x ^ 2 = 0) : ∃ u, x = bit u := by
  have h : x * (1 + x) = 0 := by rw [mul_add, mul_one, ← pow_two, hx]
  rcases mul_eq_zero.mp h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, (CharTwo.add_eq_zero.mp h).symm⟩

theorem solve (x y : K) (hx : eqn x y = 0) (hy : eqn y x = 0) :
    ∃ u v, x = coord u v ∧ y = coord v u := by
  obtain ⟨u, hu⟩ := exists_bit (param x y) (by rw [param_eq, hx, hy]; ring)
  obtain ⟨v, hv⟩ := exists_bit (param y x) (by rw [param_eq, hy, hx]; ring)
  exact ⟨u, v, by simpa only [coord, hu, hv] using param_inv x y,
    by simpa only [coord, hu, hv] using param_inv y x⟩

/-- The relative trace of the normalized jump is one. -/
theorem jump : t ^ 4 * g + (t ^ 4 * g) ^ 8 = 1 := by
  rw [mul_pow, pow_right_comm, t8, ← mul_add, add_comm g, gTrace, ← pow_add, t7]

theorem no_jump (x y : K) (hx : eqn x y + g = 0) (hy : eqn y x = 0) : False := by
  let u := param x y
  have h : u + u ^ 2 = t ^ 4 * g := by rw [param_eq, CharTwo.add_eq_zero.mp hx, hy]; ring
  let v := u + u ^ 8
  have hv : v + v ^ 2 = 1 := by
    have ht := jump
    rw [← h, show 8 = 2 ^ 3 by rfl, add_pow_char_pow, pow_right_comm] at ht
    unfold v
    rw [add_pow_char]
    exact (by rw [add_add_add_comm]; exact ht)
  have hv' : v ^ 8 = v := by
    have hu : u ^ 64 = u := by rw [← card, FiniteField.pow_card]
    unfold v
    rw [show 8 = 2 ^ 3 by rfl, add_pow_char_pow, ← pow_mul, show 2 ^ 3 * 2 ^ 3 = 64 by rfl,
      hu, add_comm]
  grind

end AlgebraicLifting.Core.F64
