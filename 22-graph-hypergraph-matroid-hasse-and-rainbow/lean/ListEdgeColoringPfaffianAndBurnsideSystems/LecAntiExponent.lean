import ListEdgeColoringPfaffianAndBurnsideSystems.LecAntiMarker

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Anti

variable {m p : ℕ}

def opposite (m : ℕ) : Equiv.Perm (I m) where
  toFun i := (i.1, !i.2)
  invFun i := (i.1, !i.2)
  left_inv i := by simp
  right_inv i := by simp

theorem opposite_involutive (i : I m) : opposite m (opposite m i) = i :=
  (opposite m).left_inv i

variable (d : I m ≃ Fin (2 * m)) (σ : Equiv.Perm (I m))

def exponent (i : I m) : ℕ :=
  (2 * m - 1 - power d σ i) + (2 * m - power d σ (opposite m i))

theorem target_point (hp : p = 2 * m + 1) (i : I m) :
    p - 1 = exponent d σ i ↔ power d σ i + power d σ (opposite m i) = 2 * m - 1 := by
  unfold exponent power
  have hx := (d (σ i)).isLt
  have hy := (d (σ (opposite m i))).isLt
  omega

theorem target_iff (hp : p = 2 * m + 1) :
    Glynn.target (I m) p = Finsupp.indicator Finset.univ (fun i _ => exponent d σ i) ↔ hit d σ := by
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

theorem exponent_coeff (hp : p = 2 * m + 1) :
    (∏ i : I m, (MvPolynomial.X i : MvPolynomial (I m) (ZMod p)) ^
      exponent d σ i).coeff (Glynn.target (I m) p) = if hit d σ then 1 else 0 := by
  rw [MvPolynomial.coeff_prod_X_pow]
  simp only [target_iff d σ hp]

theorem move_variables (p : ℕ) :
    (∏ i : I m, (MvPolynomial.X i : MvPolynomial (I m) (ZMod p)) ^ (2 * m - 1 - power d σ i)) *
    (∏ i : I m, MvPolynomial.X (opposite m i) ^ (2 * m - power d σ i)) =
      ∏ i : I m, MvPolynomial.X i ^ exponent d σ i := by
  rw [← Equiv.prod_comp (opposite m)
    (fun i => (MvPolynomial.X (opposite m i) : MvPolynomial (I m) (ZMod p)) ^
      (2 * m - power d σ i)), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [opposite_involutive, ← pow_add]
  rfl

end Lec.Anti
