import ZariskiCancellationCharZeroDimThree.ZczTBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

noncomputable section

variable (k : Type) [Field k]

/-- Two rational tests avoid any condition on the characteristic of k. -/
theorem x_ne : x k ≠ 0 := by
  let f : B k →ₐ[k] k := mkB k 1 1 1 0 (by simp)
  exact fun h => one_ne_zero (show (1 : k) = 0 by simpa [f] using congrArg f h)

theorem y_ne : y k ≠ 0 := by
  let f : B k →ₐ[k] k := mkB k 1 1 1 0 (by simp)
  exact fun h => one_ne_zero (show (1 : k) = 0 by simpa [f] using congrArg f h)

theorem z_ne : z k ≠ 0 := by
  let f : B k →ₐ[k] k := mkB k 1 1 1 0 (by simp)
  exact fun h => one_ne_zero (show (1 : k) = 0 by simpa [f] using congrArg f h)

theorem t_ne : t k ≠ 0 := by
  let f : B k →ₐ[k] k := mkB k 1 0 1 1 (by simp)
  exact fun h => one_ne_zero (show (1 : k) = 0 by simpa [f] using congrArg f h)

theorem P_ne : P k ≠ 0 := by
  let f : R k →ₐ[k] k := mkR k 1 1 0 1 0 (by simp)
  exact fun h => one_ne_zero (show (1 : k) = 0 by simpa [f] using congrArg f h)

theorem X_ne : X k ≠ 0 := by
  intro h
  exact x_ne k (by simpa using congrArg (spec k) h)

theorem Y_ne : Y k ≠ 0 := by
  intro h
  exact y_ne k (by simpa using congrArg (spec k) h)

theorem Z_ne : Z k ≠ 0 := by
  intro h
  exact z_ne k (by simpa using congrArg (spec k) h)

theorem T_ne : T k ≠ 0 := by
  intro h
  exact t_ne k (by simpa using congrArg (spec k) h)

end

end ZariskiCancellationCharZeroDimThree.Rees
