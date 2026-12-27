import ListEdgeColoringPfaffianAndBurnsideSystems.LecWideBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Wide

variable {m r p : ℕ}
variable (d : Anti.I m ≃ Fin (2 * m)) (σ : Equiv.Perm (Anti.I m))

def exponent (p : ℕ) (i : Anti.I m) : ℕ :=
  (2 * m - 1 - Anti.power d σ i) + (p - 1 - Anti.power d σ (Anti.opposite m i))

theorem target_point (hp : 2 * m < p) (i : Anti.I m) :
    p - 1 = exponent d σ p i ↔ Anti.power d σ i + Anti.power d σ (Anti.opposite m i) = 2 * m - 1 := by
  unfold exponent Anti.power
  have hx := (d (σ i)).isLt
  have hy := (d (σ (Anti.opposite m i))).isLt
  omega

theorem target_iff (hp : 2 * m < p) :
    Glynn.target (Anti.I m) p = Finsupp.indicator Finset.univ (fun i _ => exponent d σ p i) ↔ Anti.hit d σ := by
  constructor
  · intro h a
    have eq := DFunLike.congr_fun h (a, false)
    rw [Glynn.target_apply, Finsupp.indicator_of_mem (Finset.mem_univ _)] at eq
    exact (target_point d σ hp (a, false)).mp eq
  intro h
  apply Finsupp.ext
  rintro ⟨a, b⟩
  rw [Glynn.target_apply, Finsupp.indicator_of_mem (Finset.mem_univ _), target_point d σ hp]
  cases b
  · exact h a
  rw [add_comm]
  exact h a

theorem exponent_coeff (hp : 2 * m < p) :
    (∏ i : Anti.I m, (MvPolynomial.X i : MvPolynomial (Anti.I m) (R m r p)) ^
      exponent d σ p i).coeff (Glynn.target (Anti.I m) p) = if Anti.hit d σ then 1 else 0 := by
  rw [MvPolynomial.coeff_prod_X_pow]
  simp only [target_iff d σ hp]

theorem move_variables (r p : ℕ) :
    (∏ i : Anti.I m, (MvPolynomial.X i : MvPolynomial (Anti.I m) (R m r p)) ^ (2 * m - 1 - Anti.power d σ i)) *
    (∏ i : Anti.I m, MvPolynomial.X (Anti.opposite m i) ^ (p - 1 - Anti.power d σ i)) =
      ∏ i : Anti.I m, MvPolynomial.X i ^ exponent d σ p i := by
  rw [← Equiv.prod_comp (Anti.opposite m)
    (fun i => (MvPolynomial.X (Anti.opposite m i) : MvPolynomial (Anti.I m) (R m r p)) ^
      (p - 1 - Anti.power d σ i)), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Anti.opposite_involutive, ← pow_add]
  rfl

end Lec.Wide
