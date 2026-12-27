import ListEdgeColoringPfaffianAndBurnsideSystems.LecPolyGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Poly

variable {V E R : Type} [CommRing R]

/-- Endpoint counts, giving the outdegrees when each edge points from its first
endpoint to its second. -/
noncomputable def hist (s : Finset E) (a : E → V) : V →₀ ℕ :=
  ∑ i ∈ s, Finsupp.single (a i) 1

theorem hist_apply [DecidableEq V] (s : Finset E) (a : E → V) (v : V) :
    hist s a v = (s.filter (fun i => a i = v)).card := by
  simp [hist, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem hist_degree (s : Finset E) (a : E → V) : (hist s a).degree = s.card := by
  simp [hist, map_sum, Finsupp.degree_single]

theorem endpoint_product (s : Finset E) (a : E → V) :
    (∏ i ∈ s, MvPolynomial.X (a i) : MvPolynomial V R) =
      MvPolynomial.monomial (hist s a) 1 := by
  rw [hist, MvPolynomial.monomial_sum_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← MvPolynomial.X_pow_eq_monomial, pow_one]

variable [DecidableEq E]

/-- The outdegree sequence after reversing exactly the edges in the set t. -/
noncomputable def after (s t : Finset E) (a b : E → V) : V →₀ ℕ :=
  hist (s \ t) a + hist t b

theorem after_degree {s t : Finset E} (h : t ⊆ s) (a b : E → V) :
    (after s t a b).degree = s.card := by
  rw [after, map_add, hist_degree, hist_degree, Finset.card_sdiff_of_subset h,
    Nat.sub_add_cancel (Finset.card_le_card h)]

theorem orientation_expansion (s : Finset E) (a b : E → V) :
    graphPolynomial R s a b =
      ∑ t ∈ s.powerset, MvPolynomial.C ((-1 : R) ^ t.card) *
        MvPolynomial.monomial (after s t a b) 1 := by
  rw [graphPolynomial, Finset.prod_sub (fun i => MvPolynomial.X (a i))
    (fun i => MvPolynomial.X (b i)) s]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [mul_assoc, endpoint_product, endpoint_product, MvPolynomial.monomial_mul_monomial, one_mul,
    map_pow, map_neg, map_one MvPolynomial.C]
  rfl

variable [DecidableEq V]

theorem orientation_coeff (s : Finset E) (a b : E → V) (d : V →₀ ℕ) :
    (graphPolynomial R s a b).coeff d =
      ∑ t ∈ s.powerset with after s t a b = d, (-1 : R) ^ t.card := by
  rw [orientation_expansion, MvPolynomial.coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  split <;> simp

omit [DecidableEq V] in
theorem reversal_preserves_iff {s t : Finset E} (h : t ⊆ s) (a b : E → V) :
    after s t a b = hist s a ↔ hist t a = hist t b := by
  have hx : hist (s \ t) a + hist t a = hist s a := Finset.sum_sdiff h
  rw [after, ← hx, add_right_inj, eq_comm]

end Lec.Poly
