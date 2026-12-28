import ZariskiCancellationCharZeroDimThree.ZczTInduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

noncomputable section

variable (k : Type) [Field k]

theorem spec_surj : Function.Surjective (spec k) := by
  intro r
  refine inductionB k (fun b => ∃ a : R k, spec k a = b)
    (fun a => ⟨_, (spec k).commutes a⟩)
    ⟨X k, spec_X k⟩ ⟨Y k, spec_Y k⟩ ⟨Z k, spec_Z k⟩ ⟨T k, spec_T k⟩ ?_ ?_ r
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ _ _⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, map_mul _ _ _⟩

/-- The kernel computation is scheme-theoretic, with no reducedness assumption. -/
theorem spec_ker (r : R k) : spec k r = 0 ↔ P k ∣ r := by
  let I : Ideal (R k) := Ideal.span {P k}
  let q : R k →ₐ[k] (R k ⧸ I) := Ideal.Quotient.mkₐ k I
  have hq : q (P k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have he : q (X k) ^ 2 * q (Z k) = q (Y k) ^ 2 + q (T k) ^ 3 := by
    have h := congrArg q (relR k)
    rwa [map_mul, map_pow, map_add, map_add, map_pow, map_pow, map_mul, hq, zero_mul (q (X k)),
      add_zero (q (Y k) ^ 2 + q (T k) ^ 3)] at h
  let j : B k →ₐ[k] (R k ⧸ I) :=
    mkB k (q (X k)) (q (Y k)) (q (Z k)) (q (T k)) he
  have hj : j.comp (spec k) = q := by
    apply extR k (S := R k ⧸ I) (f := j.comp (spec k)) (g := q)
    · rw [AlgHom.comp_apply, spec_P, map_zero, hq]
    · rw [AlgHom.comp_apply, spec_X, show j (x k) = q (X k) from mkB_x k _ _ _ _ he]
    · rw [AlgHom.comp_apply, spec_Y, show j (y k) = q (Y k) from mkB_y k _ _ _ _ he]
    · rw [AlgHom.comp_apply, spec_Z, show j (z k) = q (Z k) from mkB_z k _ _ _ _ he]
    · rw [AlgHom.comp_apply, spec_T, show j (t k) = q (T k) from mkB_t k _ _ _ _ he]
  constructor
  · intro h
    have h0 : q r = 0 := by rw [← hj, AlgHom.comp_apply, h, map_zero]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  · rintro ⟨a, rfl⟩
    rw [map_mul, spec_P, zero_mul]

theorem spec_ideal : RingHom.ker (spec k) = Ideal.span {P k} := by
  ext r
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, spec_ker]

end

end ZariskiCancellationCharZeroDimThree.Rees
