import ListEdgeColoringPfaffianAndBurnsideSystems.LecParallelMatrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Wide


variable {m d : ℕ} (J : Anti.I m ≃ Option (Fin d)) (r p : ℕ)

def seed (i : Anti.I m) : MvPolynomial (Anti.I m) (R m r p) :=
  Skew.eps i.2 * MvPolynomial.X (Minus.mate i)

theorem offset_seed (i : Anti.I m) :
    (∑ e, MvPolynomial.C (MvPolynomial.C (Minus.offset J p e)) * direction J r p e i) =
      seed r p i := by
  let φ : ZMod p →+* R m r p := MvPolynomial.C
  have h := congrArg (MvPolynomial.map φ) (Minus.offset_base J p i)
  simp only [map_sum, map_mul, MvPolynomial.map_C, φ, direction_map J r p] at h
  rw [h]
  cases i with
  | mk a b => cases b <;> simp [seed, Anti.base, Skew.eps, Minus.mate]; ring

theorem swapped_old (i : Anti.I m) :
    MvPolynomial.commAlgEquiv (R m r p) (Anti.I m) (Complete.Edge d)
      (∑ j, MvPolynomial.C (old J r p i j) * MvPolynomial.X j) =
    MvPolynomial.C (seed r p i) +
      ∑ e, MvPolynomial.C (direction J r p e i) * MvPolynomial.X e := by
  rw [← offset_seed J r p i, map_sum, map_sum, ← Finset.sum_add_distrib]
  simp only [old, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm, direction, Finset.mul_sum, map_sum, map_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : Minus.ends J e b = i
  · rw [Fintype.sum_eq_single (Minus.ends J e (!b))]
    · cases b <;> simp [h, Skew.eps] <;> ring
    intro j hj
    simp [Ne.symm hj]
  simp [h]

theorem swapped_extra (i : Anti.I m) :
    MvPolynomial.commAlgEquiv (R m r p) (Anti.I m) (Complete.Edge d)
      (∑ j, MvPolynomial.C (extra r p i j) * MvPolynomial.X j) =
    MvPolynomial.C (MvPolynomial.C (∑ k : Fin r, MvPolynomial.X (i.1,k)) * seed r p i) := by
  rw [Fintype.sum_eq_single (Minus.mate i), extra_apply, ite_eq_left rfl]
  · cases i with
    | mk a b => cases b <;> simp [Skew.eps, seed]; ring
  intro j hj
  rw [extra_apply, ite_eq_right (Ne.symm hj), map_zero, zero_mul]

theorem swapped_row (i : Anti.I m) :
    MvPolynomial.commAlgEquiv (R m r p) (Anti.I m) (Complete.Edge d)
      (Glynn.linear (M J r p) i) = MvPolynomial.C (base r p i) +
        ∑ e, MvPolynomial.C (direction J r p e i) * MvPolynomial.X e := by
  simp only [Glynn.linear,M_apply,map_add,add_mul,Finset.sum_add_distrib]
  rw [swapped_old,swapped_extra]
  have he : base r p i = MvPolynomial.C (B m r p i.1) * seed r p i := by
    rw [base, mul_assoc]
    rfl
  rw [he,B,map_add,map_one,add_mul,one_mul,map_add,add_right_comm]

end Lec.Wide

