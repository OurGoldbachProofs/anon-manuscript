import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Quadratic
open Polynomial
variable (F K : Type) [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]

def conj : K →+* K := (FiniteField.frobeniusAlgEquivOfAlgebraic F K).toRingEquiv.toRingHom

variable {K}

theorem formula (x : K) : conj F K x = x ^ Fintype.card F := by
  exact congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic F K) x

theorem fixed (a : F) : conj F K (algebraMap F K a) = algebraMap F K a :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic F K).commutes a

variable {F}

theorem twice (h : Fintype.card K = Fintype.card F ^ 2) (x : K) :
    conj F K (conj F K x) = x := by
  rw [formula,formula,← pow_mul,← sq,← h,FiniteField.pow_card]

theorem normMinusOne (h : Fintype.card K = Fintype.card F ^ 2) :
    ∃ c : K, c * conj F K c = -1 := by
  obtain ⟨c,hc⟩ := FiniteField.norm_surjective F K (-1)
  have he : (Nat.card K - 1) / (Nat.card F - 1) = Fintype.card F + 1 := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,h]
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    rw [show Fintype.card F ^ 2 - 1 = (Fintype.card F + 1) * (Fintype.card F - 1) by
      rw [Nat.mul_sub,add_mul,sq]; omega]
    exact Nat.mul_div_cancel _ (by omega)
  refine ⟨c,?_⟩
  have H := FiniteField.algebraMap_norm_eq_pow (K := F) (x := c)
  rw [hc,map_neg,map_one,he,pow_succ,mul_comm] at H
  rw [formula,H]

theorem normOneMoving (h : Fintype.card K = Fintype.card F ^ 2) :
    ∃ t : K, t * conj F K t = 1 ∧ conj F K t ≠ t := by
  have hex : ∃ x : K, conj F K x ^ 2 ≠ x^2 := by
    by_contra! hh
    have ha (x : K) : conj F K x = x := by
      have h1 := hh (x+1)
      rw [map_add,map_one] at h1
      have h2 : 2 * (conj F K x - x) = 0 := by linear_combination h1 - hh x
      rcases mul_eq_zero.mp h2 with h'|h'
      · apply sub_eq_zero.mp
        apply eq_zero_of_pow_eq_zero (n := 2)
        linear_combination hh x - (conj F K x*x - x^2)*h'
      exact sub_eq_zero.mp h'
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    apply X_pow_sub_X_ne_zero (R := K) hq
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Function.injective_id (α := K))
    · intro i
      simp [← formula F,ha]
    rw [natDegree_X_pow_sub_X hq,h,sq]
    nlinarith
  obtain ⟨x,hx⟩ := hex
  have hx0 : x ≠ 0 := by intro e; apply hx; rw [e,map_zero]
  have hx1 : conj F K x ≠ 0 := (map_ne_zero (conj F K)).mpr hx0
  refine ⟨x / conj F K x,?_,?_⟩
  · rw [map_div₀,twice h]
    field_simp
  rw [map_div₀,twice h]
  intro he
  exact hx (by rw [sq,sq]; exact (div_eq_div_iff hx0 hx1).mp he)

theorem separate (h : Fintype.card K = Fintype.card F ^ 2) (a b : K)
    (ht : ∀ c, c * conj F K c = -1 → c * a + conj F K c * b = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨c,hc⟩ := normMinusOne h
  obtain ⟨t,ht',hn⟩ := normOneMoving h
  have hc0 : c ≠ 0 := by intro e; simp [e] at hc
  have hc1 : conj F K c ≠ 0 := (map_ne_zero (conj F K)).mpr hc0
  have H := ht (c*t) (by rw [map_mul,mul_mul_mul_comm,hc,ht',mul_one])
  rw [map_mul] at H
  constructor
  · apply (mul_eq_zero.mp (show (conj F K t-t) * c * a = 0 from ?_)).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr hn) hc0)
    linear_combination conj F K t * ht c hc - H
  apply (mul_eq_zero.mp (show (conj F K t-t) * conj F K c * b = 0 from ?_)).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hn) hc1)
  linear_combination H - t * ht c hc

end Char2Symplectic.Quadratic
