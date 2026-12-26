import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.TraceObstruction

open Matrix

variable {K : Type} [Field K]
local notation "Sq" => Matrix (Fin 4) (Fin 4) K

theorem tangent_kernel (A : Sq) :
    trace A • (1 : Sq) - A = 0 ↔ A = trace A • (1 : Sq) := by
  rw [sub_eq_zero, eq_comm]

theorem trace_unit (hc : (3 : K) = 0) : trace (1 : Sq) = 1 := by
  rw [Matrix.trace_one, Fintype.card_fin]
  have he : ((4 : ℕ) : K) = 3 + 1 := by ring
  rw [he, hc, zero_add]

theorem tangent_traceless (hc : (3 : K) = 0) (A : Sq) :
    trace (trace A • (1 : Sq) - A) = 0 := by
  rw [trace_sub, trace_smul, trace_unit hc, smul_eq_mul, mul_one, sub_self]

theorem second_trace (hc : (3 : K) = 0) (A : Sq) (e : K)
    (hne : trace (A ^ 2) = -2 * e) (h : trace (A ^ 2 + e • (1 : Sq)) = 0) :
    e = 0 := by
  rw [trace_add, trace_smul, trace_unit hc, smul_eq_mul, mul_one, hne] at h
  calc
    e = -(-2 * e + e) := by ring
    _ = 0 := by rw [h, neg_zero]

theorem singular_slice (hc : (3 : K) = 0) (J : Sq → Prop)
    (ht : ∀ A, J A → trace A = 0)
    (hjet : ∀ A, J A → ∃ e : K, trace (A ^ 2) = -2 * e ∧ J (A ^ 2 + e • (1 : Sq)))
    (A : Sq) (ha : J A) (s d : K)
    (ch : A ^ 4 - s • A + d • (1 : Sq) = 0) : d = 0 := by
  have closed : ∀ C, J C → J (C ^ 2) := by
    intro C hC
    obtain ⟨e,he,hj⟩ := hjet C hC
    have hz := second_trace hc C e he (ht _ hj)
    simpa [hz] using hj
  have ht4 := ht _ (closed _ (closed A ha))
  rw [← pow_mul] at ht4
  have tr := congrArg Matrix.trace ch
  rw [trace_add, trace_sub, trace_smul, trace_smul, trace_unit hc, ht A ha,
    smul_eq_mul, smul_eq_mul, mul_zero, mul_one, trace_zero] at tr
  change trace (A ^ 4) = 0 at ht4
  simpa [ht4] using tr

theorem coefficient_difference (a b c d u v : K)
    (h : (a + u) * (d + v) = b * c) (h0 : a*d = b*c)
    (hz : u * v = 0) : a*v + u*d = 0 := by
  calc
    a*v + u*d = (a+u)*(d+v) - a*d - u*v := by ring
    _ = 0 := by rw [h,h0,hz,sub_self,sub_zero]

end TensorRigidity.TraceObstruction
