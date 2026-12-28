import Mathlib.Algebra.BigOperators.Field
import NoetherCalogeroMoserAndBrauerObstructions.NcmCOrthogonality

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

variable {n : ℕ} {E : Type*} [Field E] {z : E}

/-- Positive-exponent Fourier coefficients, with the index read modulo n. -/
def frequency (z : E) (x : Fin n → E) (j : Fin n) : E :=
  ∑ i : Fin n, (z ^ i.val) ^ j.val * x i

theorem fourierSum (hz : IsPrimitiveRoot z n) (x : Fin n → E) (i : Fin n) :
    (∑ j : Fin n, frequency z x j / (z ^ i.val) ^ j.val) = (n : E) * x i := by
  simp only [frequency, Finset.sum_div]
  rw [Finset.sum_comm]
  calc
    _ = ∑ l : Fin n, (∑ j : Fin n, (z ^ l.val / z ^ i.val) ^ j.val) * x l := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [div_pow, div_mul_eq_mul_div]
    _ = _ := by simp [orthogonal hz, ite_mul]

theorem fourierInversion [NeZero n] (hz : IsPrimitiveRoot z n) (x : Fin n → E)
    (i : Fin n) :
    (∑ j : Fin n, frequency z x j / (z ^ i.val) ^ j.val) / n = x i := by
  rw [fourierSum hz, mul_div_cancel_left₀ _ hz.neZero'.out]

theorem frequency_ne_zero [NeZero n] {k : Type*} [Field k] [Algebra k E]
    {x : Fin n → E} (hx : LinearIndependent k x) (a : k) (j : Fin n) :
    frequency (algebraMap k E a) x j ≠ 0 := by
  intro he
  have hz := Fintype.linearIndependent_iff.mp hx (fun i : Fin n => (a ^ i.val) ^ j.val)
  have h := hz (by simpa only [Algebra.smul_def, map_pow, frequency] using he) 0
  simp at h

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
