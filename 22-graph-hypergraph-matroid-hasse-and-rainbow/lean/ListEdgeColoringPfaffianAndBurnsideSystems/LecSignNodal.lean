import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignLine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Sign


variable {d : ℕ}

def delta (d : ℕ) : ℚ := (Matrix.vandermonde (node (d := d))).det

def parity (d : ℕ) : ℤˣ := (-1) ^ (∑ i : Fin d, (Finset.Ioi i).card)

def unitQ : ℤˣ →* ℚ := (Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ)

theorem unitQ_neg : unitQ (-1) = -1 := by simp [unitQ]

theorem unitQ_sq (u : ℤˣ) : unitQ u ^ 2 = 1 := by rw [← map_pow, Int.units_sq, map_one]

theorem delta_ne_zero : delta d ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr node_inj

theorem nodal_split (i : Fin d) :
    (∏ j ∈ Finset.univ.erase i, (node i - node j)) =
      (∏ j ∈ Finset.Iio i, (node i - node j)) * ∏ j ∈ Finset.Ioi i, (node i - node j) := by
  have hs : Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
    ext j
    simp
  rw [hs, Finset.prod_union (by
    simp only [Finset.disjoint_left, Finset.mem_Iio, Finset.mem_Ioi]
    exact fun _ h => not_lt_of_ge h.le)]

theorem pos_pairs :
    (∏ i : Fin d, ∏ j ∈ Finset.Iio i, (node i - node j)) = delta d := by
  have hl (i : Fin d) : Finset.Iio i = Finset.univ.filter (fun j => j < i) := by ext; simp
  have hr (i : Fin d) : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by ext; simp
  simp only [delta, Matrix.det_vandermonde, hl, hr, Finset.prod_filter]
  rw [Finset.prod_comm]

theorem neg_pairs :
    (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (node i - node j)) = unitQ (parity d) * delta d := by
  rw [parity, map_pow, unitQ_neg, delta, Matrix.det_vandermonde,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_neg]
  simp only [neg_sub]

/-- Exact sign of the two copies of every pair in the Lagrange denominators. -/
theorem nodal_delta :
    (∏ i : Fin d, wt i) * delta d ^ 2 = unitQ (parity d) := by
  simp only [wt, Finset.prod_inv_distrib, nodal_split, Finset.prod_mul_distrib,
    pos_pairs, neg_pairs]
  have h : delta d * (unitQ (parity d) * delta d) = unitQ (parity d) * delta d ^ 2 := by ring
  rw [h, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ delta_ne_zero), mul_one]
  apply inv_eq_of_mul_eq_one_left
  rw [← pow_two, unitQ_sq]

end Lec.Sign

