module
public import DualSmaleMeanValue.DsmSmall

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

def cubic : ℂ[X] := X*(1-X)^2

lemma cubic_normal : Normal cubic 3 := by
  have e : cubic = tri (-2) 1 1 1 := by
    apply Polynomial.funext; intro z; norm_num [cubic,tri]; ring
  rw [e]
  exact tri_normal _ _ one_ne_zero (by decide : 0 < 1) (by decide : 0 < 1)

lemma cubic_roots : cubic.derivative.roots = 1 ::ₘ {(1/3:ℂ)} := by
  have h : cubic.derivative = C 3 * ((X-C 1)*(X-C (1/3:ℂ))) := by
    rw [cubic,derivative_mul,derivative_X,derivative_pow,map_sub,derivative_one,derivative_X]
    apply Polynomial.funext; intro z; norm_num; ring
  rw [h,roots_C_mul _ (by norm_num),roots_mul
    (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),roots_X_sub_C,roots_X_sub_C]
  rfl

def rawMoment (P : ℂ[X]) (k : ℕ) : ℝ :=
  (P.derivative.roots.map (fun a => ‖P.eval a/a‖^k)).sum

theorem moment_failure : Normal cubic 3 ∧ Crit cubic 1 ∧ cubic.eval 1 / 1 = 0 ∧
    rawMoment cubic 1 / 2 < 1/3 ∧ rawMoment cubic 2 / 2 < (1/3)^2 ∧ Large cubic 3 := by
  have hv : cubic.eval (1/3) / (1/3) = 4/9 := by norm_num [cubic]
  have he : cubic.eval 1 / 1 = 0 := by simp [cubic]
  have hc : Crit cubic 1 := (mem_roots cubic_normal.der_ne).mp (by rw [cubic_roots]; simp)
  have hd : Crit cubic (1/3) := (mem_roots cubic_normal.der_ne).mp (by rw [cubic_roots]; simp)
  refine ⟨cubic_normal,hc,he,?_,?_,1/3,by norm_num,hd,?_⟩
  · rw [rawMoment,cubic_roots,Multiset.map_cons,Multiset.map_singleton,
      Multiset.sum_cons,Multiset.sum_singleton,hv,he]
    norm_num
  · rw [rawMoment,cubic_roots,Multiset.map_cons,Multiset.map_singleton,
      Multiset.sum_cons,Multiset.sum_singleton,hv,he]
    norm_num
  · rw [hv]; norm_num

/-- Parseval's coefficient sum for the quotient cannot lose the constant term. -/
theorem coefficient_energy {P : ℂ[X]} {d : ℕ} (h : Normal P d)
    {s : Finset ℕ} (hs : 0 ∈ s) (r : ℝ) :
    1 ≤ ∑ j ∈ s, ‖P.coeff (j+1)‖^2 * (r^j)^2 := by
  have he := h.unit
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at he
  simp only [Nat.cast_zero,zero_add,mul_one] at he
  have h1 := Finset.single_le_sum (f:=fun j => ‖P.coeff (j+1)‖^2*(r^j)^2)
    (fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hs
  simpa [he] using h1

#print axioms cubic_normal
#print axioms cubic_roots
#print axioms moment_failure
#print axioms coefficient_energy

end DualSmaleMeanValue
