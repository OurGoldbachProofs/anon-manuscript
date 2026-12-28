import ZariskiCancellationCharZeroDimThree.ZczGDerivative

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [Field k] {p s : ℕ} [CharP k p]

/-- Differentiating q produces a competing lower bound on its degree. -/
theorem gupta_lower_bound (hs : 1 < s) (hps : ¬p ∣ s)
    (z t : Polynomial k) (ht : Polynomial.derivative t = 1) :
    t.natDegree ≤ (z ^ p + t ^ s).natDegree := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at ht
    exact zero_ne_one ht
  have hcs : Polynomial.C (s : k) ≠ 0 :=
    Polynomial.C_ne_zero.mpr ((CharP.cast_eq_zero_iff k p s).not.mpr hps)
  have h := Polynomial.natDegree_derivative_le (z ^ p + t ^ s)
  rw [Polynomial.derivative_add, gupta_frobenius_derivative, zero_add,
    Polynomial.derivative_pow, ht, mul_one, Polynomial.natDegree_mul hcs (pow_ne_zero _ ht0),
    Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow] at h
  exact (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hs)).trans
    (h.trans (Nat.sub_le _ _))

/-- The Nagata polynomial has no polynomial section over any extension of the
base field, hence cannot be carried to a variable even after adjoining variables. -/
theorem gupta_no_section [hp : Fact p.Prime] (hs : 1 < s) (hps : ¬p ∣ s)
    (z t : Polynomial k) : z ^ (p ^ 2) + t + t ^ (s * p) ≠ Polynomial.X := by
  intro h
  let q := z ^ p + t ^ s
  have he : q ^ p + t = Polynomial.X := by
    rw [show q = z ^ p + t ^ s by rfl, add_pow_char, ← pow_mul, ← pow_mul, ← sq,
      add_right_comm]
    exact h
  have ht := gupta_t_derivative q t he
  have h1 := gupta_section_bound q t he
  have h2 : t.natDegree ≤ q.natDegree := gupta_lower_bound hs hps z t ht
  have h3 := gupta_positive_degree t ht
  have h4 := (Nat.mul_le_mul_right q.natDegree hp.out.two_le).trans (h1.trans h2)
  omega

end ZariskiCancellationCharZeroDimThree
