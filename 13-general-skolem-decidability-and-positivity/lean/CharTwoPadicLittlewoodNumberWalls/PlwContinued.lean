module

public import CharTwoPadicLittlewoodNumberWalls.PlwApproximation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Plw

variable {K : Type*} [Field K]

noncomputable section

def whole (x : HahnSeries ℤ K) : Polynomial K := (polynomial_part x).choose
def digit (x : HahnSeries ℤ K) := whole x⁻¹
def gauss (x : HahnSeries ℤ K) := x⁻¹ - atInfinity (digit x)

def DigitsBounded (x : HahnSeries ℤ K) (B : ℕ) : Prop :=
  ∀ n : ℕ, gauss^[n] x ≠ 0 ∧ (digit (gauss^[n] x)).natDegree ≤ B

def Ordinary (x : HahnSeries ℤ K) (B : ℕ) : Prop :=
  ∀ Q X : Polynomial K, Q ≠ 0 → ¬ Deep (atInfinity Q * x - atInfinity X)
    (Q.natDegree + (B : ℤ) + 1)

variable {x : HahnSeries ℤ K} {B : ℕ} {Q X : Polynomial K}

theorem deep_remainder (y : HahnSeries ℤ K) : Deep (y - atInfinity (whole y)) 1 := by
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro z hz
  have h := WithTop.coe_lt_coe.mp hz
  rw [HahnSeries.coeff_sub, show (atInfinity (whole y)).coeff z = y.coeff z from
    (polynomial_part y).choose_spec _ (by omega), sub_self]

theorem gauss_deep (x : HahnSeries ℤ K) : Deep (gauss x) 1 := deep_remainder _

theorem inverse_depth (hx : x ≠ 0) : (x⁻¹).order = -x.order := by
  have h := HahnSeries.order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, HahnSeries.order_one] at h
  omega

theorem exact_degree {y : HahnSeries ℤ K} (hy : y ≠ 0)
    (hn : y.order ≤ 0) (hh : Deep (y - atInfinity X) 1) :
    X ≠ 0 ∧ (X.natDegree : ℤ) = -y.order := by
  have e : (atInfinity X).orderTop = y.orderTop := by
    have le : y.orderTop < (y - atInfinity X).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy]
      exact (WithTop.coe_lt_coe.mpr (show y.order < (1 : ℤ) by omega)).trans_le hh
    simpa only [sub_sub_cancel] using HahnSeries.orderTop_sub le
  have hx : X ≠ 0 := by
    intro hz
    rw [hz, map_zero, HahnSeries.orderTop_zero] at e
    exact HahnSeries.orderTop_ne_top.mpr hy e.symm
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero (infinity_ne_zero _ hx),
    ← HahnSeries.order_eq_orderTop_of_ne_zero hy, infinity_order _ hx, WithTop.coe_inj] at e
  exact ⟨hx, by omega⟩

theorem digit_degree (hx : x ≠ 0) (hp : Deep x 1) :
    ((digit x).natDegree : ℤ) = x.order := by
  have hl : (1 : ℤ) ≤ x.order := WithTop.coe_le_coe.mp
    (hp.trans (HahnSeries.order_eq_orderTop_of_ne_zero hx).ge)
  have h := exact_degree (inv_ne_zero hx) (by rw [inverse_depth hx]; omega) (gauss_deep x)
  exact h.2.trans (by rw [inverse_depth hx, neg_neg])

theorem digit_bounded (h : Ordinary x B) (hp : Deep x 1) :
    x ≠ 0 ∧ (digit x).natDegree ≤ B := by
  have hx : ¬ Deep x (B+1) := by
    simpa using h 1 0 one_ne_zero
  have hn : x ≠ 0 := by
    rintro rfl
    simp [Deep] at hx
  refine ⟨hn, ?_⟩
  have e := digit_degree hn hp
  by_contra! hl
  exact hx ((deep_order x).mono (by omega))

theorem gauss_ordinary (h : Ordinary x B) (hp : Deep x 1) : Ordinary (gauss x) B := by
  have hn := (digit_bounded h hp).1
  have hl : (1 : ℤ) ≤ x.order := WithTop.coe_le_coe.mp
    (hp.trans (HahnSeries.order_eq_orderTop_of_ne_zero hn).ge)
  intro U V hu hv
  let Q := U * digit x + V
  have eq : atInfinity U * x⁻¹ - atInfinity Q = atInfinity U * gauss x - atInfinity V := by
    unfold gauss Q
    rw [map_add, map_mul]
    ring
  rw [← eq] at hv
  have hdeg := exact_degree (mul_ne_zero (infinity_ne_zero U hu) (inv_ne_zero hn))
    (by rw [HahnSeries.order_mul (infinity_ne_zero U hu) (inv_ne_zero hn),
      infinity_order U hu, inverse_depth hn]; omega)
    (hv.mono (by omega))
  rw [HahnSeries.order_mul (infinity_ne_zero U hu) (inv_ne_zero hn),
    infinity_order U hu, inverse_depth hn] at hdeg
  have hd := hv.mul (deep_order x)
  have e : (atInfinity U * x⁻¹ - atInfinity Q) * x = -(atInfinity Q * x - atInfinity U) := by
    rw [sub_mul, mul_assoc, inv_mul_cancel₀ hn, mul_one, neg_sub]
  rw [e, Deep, HahnSeries.orderTop_neg] at hd
  exact h Q U hdeg.1 (Deep.mono hd (by omega))


theorem digits_ordinary (h : DigitsBounded x B) (hp : Deep x 1) : Ordinary x B := by
  intro Q
  induction Q using WellFounded.induction
    (measure (fun p : Polynomial K => p.natDegree)).wf generalizing x with
  | h Q ih =>
    intro X hq hdeep
    obtain ⟨hx,hd⟩ := h 0
    change x ≠ 0 at hx
    change (digit x).natDegree ≤ B at hd
    have hl : (1 : ℤ) ≤ x.order := WithTop.coe_le_coe.mp
      (hp.trans (HahnSeries.order_eq_orderTop_of_ne_zero hx).ge)
    have hv := digit_degree hx hp
    have hn := mul_ne_zero (infinity_ne_zero Q hq) hx
    have he : (atInfinity Q * x).order = -(Q.natDegree : ℤ) + x.order := by
      rw [HahnSeries.order_mul (infinity_ne_zero Q hq) hx, infinity_order Q hq]
    have hle : (atInfinity Q * x).order ≤ 0 := by
      by_contra! hlt
      have hsmall := ((deep_order (atInfinity Q * x)).mono (show (1 : ℤ) ≤ _ by omega)).sub
        (hdeep.mono (by omega))
      rw [sub_sub_cancel] at hsmall
      have hz : X = 0 := by
        by_contra hnz
        have := deep_poly_degree hnz hsmall
        omega
      rw [hz, map_zero, sub_zero] at hdeep
      have hh := WithTop.coe_le_coe.mp
        (hdeep.trans (HahnSeries.order_eq_orderTop_of_ne_zero hn).ge)
      omega
    obtain ⟨hX, hdeg⟩ := exact_degree hn hle (hdeep.mono (by omega))
    have hg : DigitsBounded (gauss x) B := fun n => by
      simpa only [Function.iterate_succ_apply] using h (n+1)
    have hi : X.natDegree < Q.natDegree := by omega
    apply ih X hi hg (gauss_deep x) (Q - X * digit x) hX
    have e : atInfinity X * gauss x - atInfinity (Q - X * digit x) =
        -((atInfinity Q * x - atInfinity X) * x⁻¹) := by
      rw [gauss, map_sub, map_mul, sub_mul, mul_assoc (atInfinity Q), mul_inv_cancel₀ hx]
      ring
    rw [e, Deep, HahnSeries.orderTop_neg]
    have hm := hdeep.mul (deep_order x⁻¹)
    rw [inverse_depth hx] at hm
    exact hm.mono (by omega)

theorem continued_iff (hp : Deep x 1) : Ordinary x B ↔ DigitsBounded x B := by
  refine ⟨?_, fun h => digits_ordinary h hp⟩
  intro h n
  induction n generalizing x with
  | zero => exact digit_bounded h hp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (gauss_deep x) (gauss_ordinary h hp)

end
end Plw
