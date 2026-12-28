import GraphReconstructionDeckAndAlgebraicSystems.GrdAlgMatchings

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [DecidableEq V]

theorem algFixExtend (v : V) (s : Equiv.Perm V) (hs : s v = v) :
    ∃ t : Equiv.Perm {a // a ≠ v}, Equiv.Perm.ofSubtype t = s := by
  have h (x : V) : s x ≠ v ↔ x ≠ v := by
    conv_lhs => rw [← hs]
    exact not_congr s.injective.eq_iff
  refine ⟨s.subtypePerm (p := (· ≠ v)) h, ?_⟩
  ext a
  by_cases ha : a ≠ v
  · rw [Equiv.Perm.ofSubtype_apply_of_mem (s.subtypePerm (p := (· ≠ v)) h) ha, Equiv.Perm.subtypePerm_apply]
  · obtain rfl := not_not.mp ha
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem (s.subtypePerm (p := (· ≠ a)) h) ha, hs]

variable [Fintype V]

theorem algMatchingDeletion (G : SimpleGraph V) (v : V) :
    algMatchingPolynomial (G.induce {a | a ≠ v}) =
      ∑ s ∈ algMatchings G with s v = v,
        algMatchMonomial (Fintype.card V - 1) s.support.card := by
  unfold algMatchingPolynomial
  refine Finset.sum_bij (fun s _ => Equiv.Perm.ofSubtype s) ?_ ?_ ?_ ?_
  · intro s hs
    exact Finset.mem_filter.mpr ⟨(algMemMatchings G _).mpr
      ((algMatchingExtend G s).mpr ((algMemMatchings _ s).mp hs)),
      Equiv.Perm.ofSubtype_apply_of_not_mem s (not_not.mpr rfl)⟩
  · exact fun _ _ _ _ h => Equiv.Perm.ofSubtype_injective h
  · intro s hs
    obtain ⟨hs,e⟩ := Finset.mem_filter.mp hs
    obtain ⟨t,rfl⟩ := algFixExtend v s e
    exact ⟨t, (algMemMatchings _ t).mpr ((algMatchingExtend G t).mp
      ((algMemMatchings G _).mp hs)), rfl⟩
  · intro s _
    rw [Equiv.Perm.support_ofSubtype, Finset.card_map]
    change algMatchMonomial (Fintype.card {a : V // ¬ a = v}) _ = _
    rw [Fintype.card_subtype_compl (· = v)]
    simp

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

theorem algFixedCount (s : Equiv.Perm V) :
    (Finset.univ.filter (fun v => s v = v)).card = Fintype.card V - s.support.card := by
  rw [← Finset.card_compl]
  congr 1
  ext v
  simp

theorem algDerivativeTerm (s : Equiv.Perm V) :
    Polynomial.derivative (algMatchMonomial (Fintype.card V) s.support.card) =
      ∑ v : V, if s v = v then
        algMatchMonomial (Fintype.card V - 1) s.support.card else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, algFixedCount, nsmul_eq_mul]
  have e (a b : ℕ) : a - b - 1 = a - 1 - b := by omega
  simp only [algMatchMonomial, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_X_pow, Polynomial.C_eq_natCast, e]
  rw [mul_left_comm]

theorem algMatchingDerivative (G : SimpleGraph V) :
    Polynomial.derivative (algMatchingPolynomial G) =
      ∑ v : V, algMatchingPolynomial (G.induce {a | a ≠ v}) := by
  simp_rw [algMatchingDeletion]
  rw [algMatchingPolynomial, map_sum]
  simp_rw [algDerivativeTerm, Finset.sum_filter (fun s : Equiv.Perm V => s _ = _)]
  rw [Finset.sum_comm]

end GraphReconstructionDeckAndAlgebraicSystems
