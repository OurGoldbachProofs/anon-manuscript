import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignMatching
import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignNodal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Sign


variable {V E B : Type} {d : ℕ} {I : Flags E V d} {c : E → Fin d}

variable [Fintype V]

instance (I : Flags E V d) : DecidablePred (Proper I) := by
  unfold DecidablePred Proper Function.Injective
  intro c
  infer_instance

def vertexSign (h : Proper I c) : ℤˣ := ∏ v, Equiv.Perm.sign (localPerm h v)

theorem eval_proper (h : Proper I c) :
    MvPolynomial.eval (node ∘ c) (linePoly I) =
      unitQ (vertexSign h) * delta d ^ Fintype.card V := by
  rw [line_eval, vertexSign, map_prod, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact Matrix.det_permute (localPerm h v) (Matrix.vandermonde node)

theorem eval_improper (hn : ¬ Proper I c) :
    MvPolynomial.eval (node ∘ c) (linePoly I) = 0 := by
  obtain ⟨v,hv⟩ := not_forall.mp hn
  exact line_vanish I _ v fun hi => hv fun _ _ he => hi (congrArg node he)

variable [Fintype E] [Fintype B] (J : (B × Bool) ≃ V)

omit [Fintype V] in
include J in
theorem weight_proper (h : Proper I c) :
    (∏ e, wt (c e)) = (∏ i : Fin d, wt i) ^ Fintype.card B := by
  rw [← Equiv.prod_comp (ordering J h) (fun e => wt (c e)), Fintype.prod_prod_type,
    Finset.prod_comm]
  change (∏ b, ∏ a, wt (c (factorList J h (a,b)))) = _
  simp only [factorList_color J h, Finset.prod_const, Finset.card_univ]

include J in
theorem grid_proper (h : Proper I c) :
    MvPolynomial.eval (node ∘ c) (linePoly I) * (∏ e, wt (c e)) =
      unitQ (parity d ^ Fintype.card B) * unitQ (vertexSign h) := by
  have hc : Fintype.card V = 2 * Fintype.card B := by
    rw [← Fintype.card_congr J, Fintype.card_prod, Fintype.card_bool, mul_comm]
  rw [eval_proper h, weight_proper J h, hc, pow_mul, map_pow, ← nodal_delta, mul_pow]
  ring

variable [DecidableEq E]

include J in
theorem line_coefficient (I : Flags E V d) (hd : 0 < d) :
    (linePoly I).coeff (profile E d) = unitQ (parity d ^ Fintype.card B) *
      ∑ c : {c // Proper I c}, unitQ (vertexSign c.property) := by
  rw [grid_coeff hd _ (line_degree I), ← Fintype.sum_subtype_add_sum_subtype (Proper I),
    Finset.mul_sum]
  have he : (∑ c : {c // ¬ Proper I c},
      MvPolynomial.eval (node ∘ c.val) (linePoly I) * ∏ e, wt (c.val e)) = 0 :=
    Finset.sum_eq_zero fun c _ => by rw [eval_improper c.property, zero_mul]
  rw [he, add_zero]
  exact Finset.sum_congr rfl fun c _ => grid_proper J c.property

end Lec.Sign

