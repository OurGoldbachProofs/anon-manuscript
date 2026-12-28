import ZariskiCancellationCharZeroDimThree.ZczTDomain
import ZariskiCancellationCharZeroDimThree.ZczVUnit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

noncomputable section

variable (k : Type) [Field k]

theorem atOne_X : atUnit k 1 (X k) = X₀ k := by
  rw [atUnit_X, inv_one, Units.val_one, map_one, one_mul]

theorem atOne_Z : atUnit k 1 (Z k) = Z₀ k := by
  rw [atUnit_Z, Units.val_one, map_one, one_pow, one_mul]

theorem atOne_P : atUnit k 1 (P k) = 1 := by rw [atUnit_P, Units.val_one, map_one]

/-- The specialization at one takes z to the negative of the second
coordinate in the standard Russell presentation. -/
theorem atOne_surj : Function.Surjective (atUnit k 1) := by
  intro r
  refine inductionHyp k (Cubic.eqn k) (fun b => ∃ a : R k, atUnit k 1 a = b)
    (fun a => ⟨_, (atUnit k 1).commutes a⟩) ?_ ?_ ?_ r
  · intro i
    fin_cases i
    · exact ⟨X k, atOne_X k⟩
    · refine ⟨-Z k, ?_⟩
      rw [map_neg, atOne_Z, Z₀, neg_neg]
      rfl
    · exact ⟨Y k, atUnit_Y k 1⟩
    · exact ⟨T k, atUnit_T k 1⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ _ _⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, map_mul _ _ _⟩

theorem atOne_factor {S : Type} [CommRing S] [Algebra k S]
    (q : R k →ₐ[k] S) (hq : q (P k) = 1) :
    ∃ j : Cubic.Three k →ₐ[k] S, j.comp (atUnit k 1) = q := by
  let v : Fin 4 → S := ![q (X k), -q (Z k), q (Y k), q (T k)]
  have hv : MvPolynomial.aeval v (Cubic.eqn k) = 0 := by
    rw [Cubic.eval_zero]
    change q (X k) ^ 2 * -q (Z k) + q (Y k) ^ 2 + q (T k) ^ 3 + q (X k) = 0
    have h := congrArg q (relR k)
    rw [map_mul, map_pow, map_add, map_add, map_pow, map_pow, map_mul, hq,
      one_mul (q (X k))] at h
    rw [mul_neg, h]
    ring
  let j : Cubic.Three k →ₐ[k] (S) := Charts.atPoint v hv
  have hj : j.comp (atUnit k 1) = q := by
    apply extR k (S := S) (f := j.comp (atUnit k 1)) (g := q)
    · rw [AlgHom.comp_apply, atOne_P, map_one, hq]
    · rw [AlgHom.comp_apply, atOne_X]
      exact Charts.atPoint_coord v hv 0
    · rw [AlgHom.comp_apply, atUnit_Y]
      exact Charts.atPoint_coord v hv 2
    · rw [AlgHom.comp_apply, atOne_Z, Z₀, map_neg]
      exact (congrArg Neg.neg (Charts.atPoint_coord v hv 1)).trans (neg_neg _)
    · rw [AlgHom.comp_apply, atUnit_T]
      exact Charts.atPoint_coord v hv 3
  exact ⟨j, hj⟩

theorem atOne_ker (r : R k) : atUnit k 1 r = 0 ↔ (P k - 1) ∣ r := by
  let I : Ideal (R k) := Ideal.span {P k - 1}
  let q : R k →ₐ[k] (R k ⧸ I) := Ideal.Quotient.mkₐ k I
  have hq : q (P k - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [map_sub, map_one, sub_eq_zero] at hq
  obtain ⟨j, hj⟩ := atOne_factor k (S := R k ⧸ I) q hq
  constructor
  · intro h
    have h0 : q r = 0 := by rw [← hj, AlgHom.comp_apply, h, map_zero]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  · rintro ⟨a, rfl⟩
    rw [map_mul, map_sub, atOne_P, map_one, sub_self, zero_mul]

theorem atOne_ideal : RingHom.ker (atUnit k 1) = Ideal.span {P k - 1} := by
  ext r
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, atOne_ker]

def oneEquiv : (R k ⧸ Ideal.span {P k - 1}) ≃ₐ[k] Cubic.Three k :=
  (Ideal.quotientEquivAlgOfEq k (atOne_ideal k).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (atOne_surj k))

end

end ZariskiCancellationCharZeroDimThree.Rees
