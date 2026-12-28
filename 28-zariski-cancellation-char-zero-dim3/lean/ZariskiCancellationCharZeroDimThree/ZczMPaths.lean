import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Polynomial.UniqueFactorization

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Compression

noncomputable section

variable {k B : Type} [Field k] [CommRing B] [Algebra k B]

theorem unit_path {a b : Polynomial k} {c : k} (hc : c ≠ 0)
    (h : a*b = Polynomial.C c) (u v : k) :
    Polynomial.aeval u a = Polynomial.aeval v a := by
  have hn : a*b ≠ 0 := by rw [h]; exact Polynomial.C_ne_zero.mpr hc
  have hd := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    Polynomial.natDegree_C] at hd
  have ha := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_add_eq_zero_right hd)
  rw [ha, Polynomial.aeval_C, Polynomial.aeval_C]

theorem glue [Infinite k] (r s : k) (l m : B →ₐ[k] Polynomial k)
    (a b : B)
    (bridge : ∀ c : k, c ≠ 0 → ∃ u : B →ₐ[k] Polynomial k,
      (Polynomial.aeval r).comp u = (Polynomial.aeval c).comp l ∧
      (Polynomial.aeval s).comp u = (Polynomial.aeval c).comp m ∧
      u (a*b) = Polynomial.C c) : l a = m a := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0:k))).mono
  intro c hc
  obtain ⟨u,hu,hv,hp⟩ := bridge c hc.2
  rw [map_mul] at hp
  exact (AlgHom.congr_fun hu a).symm.trans
    ((unit_path hc.2 hp r s).trans (AlgHom.congr_fun hv a))

end

end ZariskiCancellationCharZeroDimThree.Compression
