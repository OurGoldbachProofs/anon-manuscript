import ZariskiCancellationCharZeroDimThree.ZczRCongruence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

theorem res_eval_normal (d : Polynomial k) (G : MvPolynomial (Fin 3) k) (x z t : R) :
    MvPolynomial.aeval ![x,z,t] (resNormal d G) =
      z + Polynomial.aeval x d * MvPolynomial.aeval ![x,z,t] G := by
  rw [resNormal, map_add, MvPolynomial.aeval_X, map_mul, ← Polynomial.aeval_algHom_apply,
    MvPolynomial.aeval_X]
  rfl

theorem res_eval_next (d : Polynomial k) (G : MvPolynomial (Fin 3) k) (x z t : R) :
    MvPolynomial.aeval ![x,z,t] (resNext d G) =
      let u := z - MvPolynomial.aeval ![x,0,t] G
      u + MvPolynomial.aeval ![x,Polynomial.aeval x d * u,t] G := by
  simp only [resNext, map_add, map_sub, map_mul, res_map_eval, map_zero,
    ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  rfl

/-- From a solution of exponent m to a solution of exponent m+1. -/
noncomputable def resRaise (d : Polynomial k) (G : MvPolynomial (Fin 3) k)
    (v : Fin 4 → R) : Fin 4 → R :=
  let x := v 0
  let t := v 3
  ![x,v 1,Polynomial.aeval x d * (v 2 - MvPolynomial.aeval ![x,0,t] G),t]

/-- The inverse transformation does not divide by the coefficient d. -/
noncomputable def resLower (d : Polynomial k) (m : ℕ) (G : MvPolynomial (Fin 3) k)
    (v : Fin 4 → R) : Fin 4 → R :=
  let x := v 0
  let t := v 3
  let z := (Polynomial.aeval x d) ^ m * v 1 - MvPolynomial.aeval ![x,v 2,t] G
  ![x,v 1,z + MvPolynomial.aeval ![x,0,t] G,t]

theorem res_raise_natural (d : Polynomial k) (G : MvPolynomial (Fin 3) k)
    (e : R →ₐ[k] S) (v : Fin 4 → R) :
    resRaise d G (fun i => e (v i)) = fun i => e (resRaise d G v i) := by
  simp only [resRaise, res_map_tuple, map_mul, map_sub, res_map_eval, map_zero,
    ← Polynomial.aeval_algHom_apply]

theorem res_lower_natural (d : Polynomial k) (m : ℕ) (G : MvPolynomial (Fin 3) k)
    (e : R →ₐ[k] S) (v : Fin 4 → R) :
    resLower d m G (fun i => e (v i)) = fun i => e (resLower d m G v i) := by
  simp only [resLower, res_map_tuple, map_mul, map_pow, map_add, map_sub, res_map_eval,
    map_zero, ← Polynomial.aeval_algHom_apply]

end ZariskiCancellationCharZeroDimThree
