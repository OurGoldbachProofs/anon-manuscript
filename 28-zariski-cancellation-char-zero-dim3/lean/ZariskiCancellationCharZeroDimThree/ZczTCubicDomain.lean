import ZariskiCancellationCharZeroDimThree.ZczTOne
import ZariskiCancellationCharZeroDimThree.ZczTFiber

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

noncomputable section

variable (k : Type) [Field k]

/-- The Russell cubic is primitive of degree one in its second variable. -/
theorem primeCubic : Prime (Cubic.eqn k) := by
  apply (MulEquiv.prime_iff (rees_split k 3 1)).mp
  rw [Cubic.eqn, map_add, map_add, map_add, map_mul, map_pow, rees_split_zero, map_pow,
    map_pow, rees_split_succ k 1 0 0 (by decide), rees_split_succ k 1 2 1 (by decide),
    rees_split_succ k 1 3 2 (by decide), ← map_pow, ← map_pow, ← map_pow,
    add_assoc, add_assoc, ← map_add, ← map_add]
  let b : MvPolynomial (Fin 3) k :=
    MvPolynomial.X 1 ^ 2 + (MvPolynomial.X 2 ^ 3 + MvPolynomial.X 0)
  have hv : MvPolynomial.aeval ![(0 : k),1,0] (-b) ≠ 0 := by simp [b]
  have h := rees_primitive k 0 (-b) ![0,1,0] rfl hv
  rw [map_neg, sub_neg_eq_add] at h
  exact h

theorem domainCubic : IsDomain (Cubic.Three k) := by
  apply (Ideal.Quotient.isDomain_iff_prime (Ideal.span {Cubic.eqn k})).mpr
  exact (Ideal.span_singleton_prime (primeCubic k).ne_zero).mpr (primeCubic k)

end

end ZariskiCancellationCharZeroDimThree.Rees
