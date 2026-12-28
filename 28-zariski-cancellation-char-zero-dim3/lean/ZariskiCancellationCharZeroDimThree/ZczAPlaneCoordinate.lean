import ZariskiCancellationCharZeroDimThree.ZczARelativeDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Rectification via a section and an algebraic path to the generic point.
The path keeps the proposed first coordinate constant. -/
theorem aeh_plane_coordinate (v : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k)
    {f : MvPolynomial (Fin 2) k} (hf : v f = Polynomial.X)
    (j : MvPolynomial (Fin 2) k →ₐ[k] Polynomial L) (hj : Function.Injective j)
    (hc : ∃ c, j f = Polynomial.C c)
    (hz : ∀ a, v a = 0 → Polynomial.aeval (0 : L) (j a) = 0) :
    ∃ g : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k, g f = MvPolynomial.X 0 := by
  have : (RingHom.ker v).IsPrime := RingHom.ker_isPrime v
  have hp := aeh_plane_height v hf
  have : (RingHom.ker v).IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hp
  let h := Submodule.IsPrincipal.generator (RingHom.ker v)
  have hs : Ideal.span {h} = RingHom.ker v := Ideal.span_singleton_generator _
  have hh : 0 < (j h).natDegree := by
    apply Nat.pos_of_ne_zero
    intro h0
    have he := hz h (RingHom.mem_ker.mp (Submodule.IsPrincipal.generator_mem _))
    obtain ⟨b, hb⟩ := Polynomial.natDegree_eq_zero.mp h0
    rw [← hb, Polynomial.aeval_C, Algebra.algebraMap_self_apply] at he
    rw [he, map_zero] at hb
    exact (RingHom.ker v).ne_bot_of_height_eq_one hp
      (hs.symm.trans (Ideal.span_singleton_eq_bot.mpr (hj (hb.symm.trans (map_zero j).symm))))
  have hd : ∀ a, v a = 0 → h ∣ a := by
    intro a ha
    rw [← Ideal.mem_span_singleton, hs, RingHom.mem_ker]
    exact ha
  have hdeg : ∀ p : Polynomial k, (j (Polynomial.aeval f p)).natDegree = 0 := by
    intro p
    obtain ⟨c, hc'⟩ := hc
    rw [← Polynomial.aeval_algHom_apply, hc']
    change (Polynomial.aeval (Polynomial.CAlgHom (R := k) c) p).natDegree = 0
    rw [Polynomial.aeval_algHom_apply, Polynomial.CAlgHom_apply, Polynomial.natDegree_C]
  let F : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k := MvPolynomial.aeval ![f,h]
  have hsur : Function.Surjective F := aeh_relative_surjective v hf hd j hj hdeg hh
  refine ⟨(AlgEquiv.ofBijective F ⟨aeh_plane_injective F hsur, hsur⟩).symm, ?_⟩
  rw [AlgEquiv.symm_apply_eq]
  exact (show F (MvPolynomial.X 0) = f from MvPolynomial.aeval_X _ _).symm

end ZariskiCancellationCharZeroDimThree
