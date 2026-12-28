import ZariskiCancellationCharZeroDimThree.ZczTSpecialization
import ZariskiCancellationCharZeroDimThree.ZczTNonzero
import ZariskiCancellationCharZeroDimThree.ZczTLinear

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

noncomputable section

variable (k : Type) [Field k]

theorem primeR : Prime (eqR k) := by
  apply (MulEquiv.prime_iff (rees_split k 4 3)).mp
  rw [eqR, map_sub, map_mul, map_pow, rees_split_zero, map_add, map_add, map_pow, map_pow,
    map_mul, rees_split_succ k 3 1 0 (by decide), rees_split_succ k 3 2 1 (by decide),
    rees_split_succ k 3 4 3 (by decide), rees_split_succ k 3 0 2 (by decide),
    ← map_pow, ← map_pow, ← map_pow, ← map_add, ← map_mul, ← map_add]
  exact rees_primitive k 0 _ ![0,1,0,0] rfl (by simp)

theorem primeB : Prime (eqB k) := by
  apply (MulEquiv.prime_iff (rees_split k 3 2)).mp
  rw [eqB, map_sub, map_mul, map_pow, rees_split_zero, map_add, map_pow, map_pow,
    rees_split_succ k 2 0 1 (by decide), rees_split_succ k 2 1 0 (by decide),
    rees_split_succ k 2 3 2 (by decide), ← map_pow, ← map_pow, ← map_pow, ← map_add]
  exact rees_primitive k 1 _ ![1,0,0] rfl (by simp)

theorem domainR : IsDomain (R k) := by
  apply (Ideal.Quotient.isDomain_iff_prime (Ideal.span {eqR k})).mpr
  exact (Ideal.span_singleton_prime (primeR k).ne_zero).mpr (primeR k)

theorem domainB : IsDomain (B k) := by
  apply (Ideal.Quotient.isDomain_iff_prime (Ideal.span {eqB k})).mpr
  exact (Ideal.span_singleton_prime (primeB k).ne_zero).mpr (primeB k)

end

end ZariskiCancellationCharZeroDimThree.Rees
