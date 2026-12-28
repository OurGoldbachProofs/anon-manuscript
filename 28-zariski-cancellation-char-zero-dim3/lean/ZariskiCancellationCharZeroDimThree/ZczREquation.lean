import ZariskiCancellationCharZeroDimThree.ZczRPoint
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- x,y,z,t are the four ambient coordinates. The coefficient of y
is the m-th power of a polynomial in x. -/
noncomputable def resEquation (d : Polynomial k) (m : ℕ) (P : MvPolynomial (Fin 3) k) :
    MvPolynomial (Fin 4) k :=
  let X : Fin 4 → MvPolynomial (Fin 4) k := MvPolynomial.X
  (Polynomial.aeval (X 0) d) ^ m * X 1 - MvPolynomial.aeval ![X 0, X 2, X 3] P

theorem res_map_triple (e : R →ₐ[k] S) (x z t : R) :
    (fun i => e (![x,z,t] i)) = ![e x,e z,e t] := by
  funext i
  fin_cases i <;> rfl

theorem res_map_tuple (e : R →ₐ[k] S) (x y z t : R) :
    (fun i => e (![x,y,z,t] i)) = ![e x,e y,e z,e t] := by
  funext i
  fin_cases i <;> rfl

theorem res_tuple_eta {T : Type} (v : Fin 4 → T) : ![v 0,v 1,v 2,v 3] = v := by
  funext i
  fin_cases i <;> rfl

theorem res_triple_eta {T : Type} (v : Fin 3 → T) : ![v 0,v 1,v 2] = v := by
  funext i
  fin_cases i <;> rfl

theorem res_map_eval (e : R →ₐ[k] S) (x z t : R) (P : MvPolynomial (Fin 3) k) :
    e (MvPolynomial.aeval ![x,z,t] P) = MvPolynomial.aeval ![e x,e z,e t] P := by
  rw [← Charts.transport, res_map_triple]

theorem res_equation_iff (d : Polynomial k) (m : ℕ) (P : MvPolynomial (Fin 3) k)
    (v : Fin 4 → R) :
    MvPolynomial.aeval v (resEquation d m P) = 0 ↔
      (Polynomial.aeval (v 0) d) ^ m * v 1 = MvPolynomial.aeval ![v 0,v 2,v 3] P := by
  simp only [resEquation, map_sub, map_mul, map_pow, ← Polynomial.aeval_algHom_apply,
    res_map_eval, MvPolynomial.aeval_X, sub_eq_zero]

end ZariskiCancellationCharZeroDimThree
