module
public import DualSmaleMeanValue.DsmBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

lemma primitives : Function.Surjective (derivative (R := ℂ)) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a+b, map_add _ _ _⟩
  | monomial n a =>
    refine ⟨monomial (n+1) (a / ((n+1 : ℕ) : ℂ)), ?_⟩
    rw [derivative_monomial, Nat.add_sub_cancel, div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]

def prim : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  (LinearMap.exists_rightInverse_of_surjective derivative
    (LinearMap.range_eq_top.mpr primitives)).choose

def area : ℂ[X] →ₗ[ℂ] ℂ where
  toFun p := (prim p).eval 1 - (prim p).eval 0
  map_add' p q := by simp only [map_add, eval_add]; ring
  map_smul' a p := by simp only [map_smul, eval_smul, RingHom.id_apply, smul_sub]

lemma area_der (p : ℂ[X]) : area (derivative p) = p.eval 1 - p.eval 0 := by
  have e : derivative (prim (derivative p)) = derivative p :=
    DFunLike.congr_fun (LinearMap.exists_rightInverse_of_surjective derivative
      (LinearMap.range_eq_top.mpr primitives)).choose_spec (derivative p)
  have eq := eq_C_of_derivative_eq_zero
    (show derivative (prim (derivative p) - p) = 0 by rw [map_sub, e, sub_self])
  have h1 := congrArg (eval (1 : ℂ)) eq
  have h0 := congrArg (eval (0 : ℂ)) eq
  simp only [eval_sub, eval_C] at h1 h0
  change (prim (derivative p)).eval 1 - (prim (derivative p)).eval 0 = _
  linear_combination h1 - h0

lemma area_scale (a : ℂ) (p : ℂ[X]) : area (C a * p) = a * area p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

lemma area_power (u : ℂ) (n : ℕ) :
    ((n : ℂ)+1) * u * area ((1 - C u * X) ^ n) = 1 - (1-u) ^ (n+1) := by
  have e := area_der ((1 - C u * X) ^ (n+1))
  rw [derivative_pow, Nat.add_sub_cancel, map_sub, derivative_one, derivative_C_mul,
    derivative_X, mul_one, zero_sub, mul_neg, mul_right_comm, ← map_mul, map_neg,
    area_scale] at e
  simp only [eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_one,
    mul_zero, sub_zero, one_pow, Nat.cast_add, Nat.cast_one] at e
  linear_combination -e

lemma area_at_one (n : ℕ) :
    ((n : ℂ)+1) * area ((1-X) ^ n) = 1 := by simpa using area_power 1 n

def factors (s : Multiset ℂ) : ℂ[X] :=
  (s.map fun w => 1 - C w * X).prod

lemma factors_cons (w : ℂ) (s : Multiset ℂ) :
    factors (w ::ₘ s) = (1-C w*X) * factors s := by simp [factors]

variable {P : ℂ[X]} {d : ℕ} {z : ℂ}

lemma Normal.scaled (h : Normal P d) (z : ℂ) :
    P.derivative.comp (C z * X) =
    factors (P.derivative.roots.map (fun a => z/a)) := by
  classical
  apply Polynomial.funext
  intro x
  have E : 1 = P.derivative.leadingCoeff *
      (P.derivative.roots.map (fun a => 0 - a)).prod :=
    h.unit.symm.trans ((IsAlgClosed.splits _).eval_eq_prod_roots 0)
  rw [eval_comp, eval_mul, eval_C, eval_X, (IsAlgClosed.splits _).eval_eq_prod_roots,
    factors, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
  conv_rhs => rw [← one_mul (Multiset.prod _), E, mul_assoc]
  rw [← Multiset.prod_map_mul]
  congr 2
  apply Multiset.map_congr rfl
  intro a ha
  have hn := h.crit_ne (z := a) ((mem_roots h.der_ne).mp ha)
  simp only [Function.comp_apply, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  field_simp
  ring

lemma Normal.secant (h : Normal P d) (hz : Crit P z) :
    ∃ s : Multiset ℂ, s.card = d - 2 ∧
      P.derivative.roots = z ::ₘ s ∧
      P.eval z / z = area ((1-X) * factors (s.map fun a => z/a)) := by
  have zn := h.crit_ne hz
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ((mem_roots h.der_ne).mpr hz)
  have hc := h.crit_card
  rw [hs, Multiset.card_cons] at hc
  refine ⟨s, by omega, hs, ?_⟩
  have e := area_der (P.comp (C z * X))
  rw [derivative_comp, derivative_C_mul, derivative_X, mul_one, area_scale,
    h.scaled, hs, Multiset.map_cons, div_self zn, factors_cons, map_one, one_mul] at e
  simp only [eval_comp, eval_mul, eval_C, eval_X, mul_one, mul_zero, h.zero, sub_zero] at e
  exact (div_eq_iff zn).mpr (e.symm.trans (mul_comm _ _))

lemma Normal.coincident (h : Normal P d) (hd : 2 ≤ d) (hz : Crit P z)
    (he : ∀ a ∈ P.derivative.roots, a = z) : P = model d z⁻¹ := by
  have zn := h.crit_ne hz
  apply polynomial_unique _ (h.zero.trans (model_normal (by omega : 0 < d) (inv_ne_zero zn)).zero.symm)
  have H := h.scaled 1
  rw [map_one, one_mul, comp_X, factors, Multiset.map_map] at H
  rw [H, model_derivative (by omega) (inv_ne_zero zn)]
  have e : P.derivative.roots.map
      ((fun w : ℂ => 1 - C w * X) ∘ (fun a : ℂ => 1 / a)) =
      P.derivative.roots.map (Function.const ℂ (1 - C z⁻¹ * X)) := by
    apply Multiset.map_congr rfl
    intro a ha
    simp [he a ha]
  rw [e, Multiset.map_const, Multiset.prod_replicate, h.crit_card]

theorem quadratic (h : Normal P 2) : Sharp P 2 := by
  obtain ⟨z,hz,_⟩ := h.nearest le_rfl
  obtain ⟨s,hs,he,_⟩ := h.secant hz
  refine Or.inr ⟨_, inv_ne_zero (h.crit_ne hz), h.coincident le_rfl hz ?_⟩
  rw [he, Multiset.card_eq_zero.mp hs]
  simp

#print axioms primitives
#print axioms area_der
#print axioms area_scale
#print axioms area_power
#print axioms area_at_one
#print axioms factors_cons
#print axioms Normal.scaled
#print axioms Normal.secant
#print axioms Normal.coincident
#print axioms quadratic

end DualSmaleMeanValue
