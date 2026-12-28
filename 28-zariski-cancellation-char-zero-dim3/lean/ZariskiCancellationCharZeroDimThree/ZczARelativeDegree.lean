import ZariskiCancellationCharZeroDimThree.ZczAPlaneKernel
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- A plane section gives a polynomial coordinate if the transverse parameter
has positive degree in an injective polynomial realization over a larger field. -/
theorem aeh_relative_surjective (v : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k)
    {f h : MvPolynomial (Fin 2) k} (hf : v f = Polynomial.X)
    (hd : ∀ a, v a = 0 → h ∣ a)
    (j : MvPolynomial (Fin 2) k →ₐ[k] Polynomial L) (hj : Function.Injective j)
    (hc : ∀ p : Polynomial k, (j (Polynomial.aeval f p)).natDegree = 0)
    (hh : 0 < (j h).natDegree) (a : MvPolynomial (Fin 2) k) :
    ∃ q : MvPolynomial (Fin 2) k, MvPolynomial.aeval ![f,h] q = a := by
  let g : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k := MvPolynomial.aeval ![f,h]
  let u : MvPolynomial (Fin 2) k := Polynomial.aeval (MvPolynomial.X 0) (v a)
  have hu : g u = Polynomial.aeval f (v a) := by
    dsimp only [u]
    rw [← Polynomial.aeval_algHom_apply]
    rw [show g (MvPolynomial.X 0) = f from MvPolynomial.aeval_X _ _]
  by_cases ha : a - g u = 0
  · exact ⟨u, (sub_eq_zero.mp ha).symm⟩
  obtain ⟨b, hb⟩ := hd (a - g u) (by
    rw [map_sub, hu, ← Polynomial.aeval_algHom_apply, hf, Polynomial.aeval_X_left_apply, sub_self])
  have hb0 : j b ≠ 0 := by
    intro h0
    have : b = 0 := hj (h0.trans (map_zero j).symm)
    exact ha (by rw [hb, this, mul_zero])
  have hh0 : j h ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hh
    exact lt_irrefl _ hh
  have hlt : (j b).natDegree < (j a).natDegree := by
    have he := Polynomial.natDegree_sub_le (j a) (j (g u))
    rw [← map_sub, hb, map_mul, Polynomial.natDegree_mul hh0 hb0, hu, hc, max_eq_left
      (Nat.zero_le _)] at he
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_left hh) he
  obtain ⟨q, hq⟩ := aeh_relative_surjective v hf hd j hj hc hh b
  refine ⟨MvPolynomial.X 1 * q + u, ?_⟩
  change g (MvPolynomial.X 1 * q + u) = a
  change g q = b at hq
  rw [map_add, map_mul, hq, show g (MvPolynomial.X 1) = h from MvPolynomial.aeval_X _ _,
    ← hb, sub_add_cancel]
termination_by (j a).natDegree

end ZariskiCancellationCharZeroDimThree
