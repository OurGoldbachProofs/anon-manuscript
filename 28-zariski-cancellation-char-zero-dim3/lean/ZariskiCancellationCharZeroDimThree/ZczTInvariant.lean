import ZariskiCancellationCharZeroDimThree.ZczTTransverse
import ZariskiCancellationCharZeroDimThree.ZczTSupport
import ZariskiCancellationCharZeroDimThree.ZczACubicSection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

noncomputable section

variable {k : Type} [Field k] [CharZero k]

/-- Clearing a power of x introduces no extra invariants. Restrict the putative
invariant to a polynomial section, then cancel the same power of x upstairs. -/
theorem axis_descent {f : Cubic.Three k} {n : ℕ} {q : Polynomial k}
    (hq : Polynomial.aeval (Cubic.x k) q = Cubic.x k ^ n * Polynomial.C f) :
    Polynomial.aeval (X₀ k) (aeh_cubicSection k (Polynomial.C f)) = f := by
  have he := congrArg (aeh_cubicSection k) hq
  rw [← Polynomial.aeval_algHom_apply, map_mul, map_pow, aeh_cubicSection_x,
    Polynomial.aeval_X_left_apply] at he
  apply Polynomial.C_injective
  apply Cubic.cancelX n
  have hx : Polynomial.CAlgHom (R := k) (X₀ k) = Cubic.x k := rfl
  rw [← Polynomial.CAlgHom_apply (R := k), ← Polynomial.aeval_algHom_apply, hx]
  calc
    _ = Polynomial.aeval (Cubic.x k) q := by rw [he, map_mul, map_pow, Polynomial.aeval_X]
    _ = _ := hq

/-- Two horizontal shears suffice for the upper inclusion in the Russell invariant. -/
theorem cubic_ML_le (k : Type) [Field k] [CharZero k] :
    ML k (Cubic.Three k) ≤ Algebra.adjoin k ({X₀ k} : Set (Cubic.Three k)) := by
  intro f hf
  obtain ⟨n, p, hp⟩ := Cubic.numerator k (Polynomial.C f)
  obtain ⟨q, hq⟩ := axis_polynomial p 0 (base_transverse hf hp)
  rw [← hq, ← Polynomial.aeval_algHom_apply, Cubic.evX] at hp
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨_, axis_descent (f := f) (n := n) (q := q) hp⟩

end

end ZariskiCancellationCharZeroDimThree.Rees
