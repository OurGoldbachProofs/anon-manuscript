module

public import CharTwoPadicLittlewoodNumberWalls.PlwTransferSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Plw

variable {K : Type*} [Field K]


/-- A pole bound or a zero of specified order at infinity. -/
def Deep (x : HahnSeries ℤ K) (d : ℤ) : Prop := (d : WithTop ℤ) ≤ x.orderTop

variable {x y : HahnSeries ℤ K} {i j : ℤ}

theorem Deep.mono (h : Deep x i) (e : j ≤ i) : Deep x j :=
  le_trans (WithTop.coe_le_coe.mpr e) h

theorem Deep.add (h : Deep x i) (g : Deep y i) : Deep (x+y) i :=
  le_trans (le_min h g) HahnSeries.min_orderTop_le_orderTop_add

theorem Deep.sub (h : Deep x i) (g : Deep y i) : Deep (x-y) i :=
  le_trans (le_min h g) HahnSeries.min_orderTop_le_orderTop_sub

theorem Deep.mul (h : Deep x i) (g : Deep y j) : Deep (x*y) (i+j) := by
  unfold Deep
  rw [WithTop.coe_add, HahnSeries.orderTop_mul]
  exact add_le_add h g

theorem Deep.vanish (h : Deep x i) (e : j < i) : x.coeff j = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr e).trans_le h)

theorem deep_order (x : HahnSeries ℤ K) : Deep x x.order := by
  by_cases h : x = 0
  · simp [h, Deep]
  exact (HahnSeries.order_eq_orderTop_of_ne_zero h).le

theorem deep_poly (P : Polynomial K) : Deep (atInfinity P) (-(P.natDegree : ℤ)) :=
  HahnSeries.le_orderTop_iff_forall.mpr fun _ h =>
    infinity_above_degree P (WithTop.coe_lt_coe.mp h)

theorem deep_poly_degree {P : Polynomial K} (hp : P ≠ 0) (h : Deep (atInfinity P) i) :
    i ≤ -(P.natDegree : ℤ) := by
  by_contra! hl
  exact (Polynomial.leadingCoeff_ne_zero.mpr hp)
    ((infinity_leading P).symm.trans (h.vanish hl))

theorem poly_positive_zero (P : Polynomial K) (z : ℤ) (hz : 0 < z) :
    (atInfinity P).coeff z = 0 := by
  conv_lhs => lhs; arg 2; rw [P.as_sum_range_C_mul_X_pow]
  rw [map_sum, HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun b _ => by
    rw [infinity_monomial, HahnSeries.coeff_single_of_ne (by omega)]

theorem polynomial_part (x : HahnSeries ℤ K) :
    ∃ P : Polynomial K, ∀ z ≤ (0 : ℤ), (atInfinity P).coeff z = x.coeff z := by
  let n := (-x.order).toNat
  refine ⟨∑ j ∈ Finset.range (n+1), Polynomial.C (x.coeff (-j : ℤ)) *
    Polynomial.X ^ j, ?_⟩
  intro z hz
  rw [map_sum, HahnSeries.coeff_sum]
  by_cases h : x.order ≤ z
  · rw [Finset.sum_eq_single_of_mem (-z).toNat (Finset.mem_range.mpr (by unfold n; omega))]
    · rw [infinity_monomial, show -((-z).toNat : ℤ) = z by omega, HahnSeries.coeff_single_same]
    intro b _ hb
    rw [infinity_monomial, HahnSeries.coeff_single_of_ne (by omega)]
  · rw [(deep_order x).vanish (by omega)]
    exact Finset.sum_eq_zero fun b _ => by
      rw [infinity_monomial]
      by_cases hb : z = -(b : ℤ)
      · rw [← hb, HahnSeries.coeff_single_same, (deep_order x).vanish (by omega)]
      rw [HahnSeries.coeff_single_of_ne hb]

/-- Dirichlet's lemma by comparing the first n negative coefficients. -/
theorem dirichlet [Finite K] (x : HahnSeries ℤ K) (n : ℕ) :
    ∃ Y X : Polynomial K, Y ≠ 0 ∧ Y.natDegree ≤ n ∧
      Deep (atInfinity Y * x - atInfinity X) (n+1) := by
  classical
  let := Fintype.ofFinite K
  let e := (Polynomial.degreeLTEquiv K (n+1)).symm
  let f (u : Fin (n+1) → K) (i : Fin n) :=
    (atInfinity (e u).val * x).coeff (i.val+1 : ℤ)
  have hc : Fintype.card (Fin n → K) < Fintype.card (Fin (n+1) → K) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact pow_lt_pow_right₀ Fintype.one_lt_card (Nat.lt_succ_self n)
  obtain ⟨u,v,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let Y := (e u - e v).val
  have hy : Y ≠ 0 := fun h => hne (e.injective (sub_eq_zero.mp (Subtype.ext h)))
  have hd : Y.natDegree ≤ n := by
    have h := Polynomial.mem_degreeLT.mp (e u - e v).property
    change Y.degree < _ at h
    rw [Polynomial.degree_eq_natDegree hy, Nat.cast_lt] at h
    omega
  obtain ⟨X,hX⟩ := polynomial_part (atInfinity Y * x)
  refine ⟨Y, X, hy, hd, HahnSeries.le_orderTop_iff_forall.mpr ?_⟩
  intro z hz
  have hlt := WithTop.coe_lt_coe.mp hz
  rw [HahnSeries.coeff_sub]
  by_cases h : z ≤ 0
  · rw [hX z h, sub_self]
  rw [poly_positive_zero _ _ (by omega), sub_zero]
  change (atInfinity ((e u).val - (e v).val) * x).coeff _ = _
  rw [map_sub, sub_mul, HahnSeries.coeff_sub, sub_eq_zero]
  let i : Fin n := ⟨z.toNat-1, by omega⟩
  have hi : (i.val : ℤ) + 1 = z := by simp [i]; omega
  rw [← hi]
  exact congrFun he i

theorem approximation_bound {P Q X : Polynomial K} {B : ℕ} (h : exponentBound P x B)
    (hq : Q ≠ 0) (hdeep : Deep (atInfinity Q * x - atInfinity X) i) :
    i + (multiplicity P Q * P.natDegree : ℕ) ≤ (Q.natDegree : ℤ) + B := by
  obtain ⟨n,hn,he⟩ := h Q hq
  by_contra! hl
  have eq := hdeep.vanish (show (n : ℤ) + 1 < i by omega)
  rw [HahnSeries.coeff_sub, poly_positive_zero _ _ (by omega), sub_zero] at eq
  exact he eq

theorem rational_littlewood {P Q X : Polynomial K} (hq : Q ≠ 0)
    (he : atInfinity Q * x = atInfinity X) (B : ℕ) : ¬ exponentBound P x B := by
  intro h
  obtain ⟨n,_,hn⟩ := h Q hq
  exact hn (he ▸ poly_positive_zero X _ (by omega))

end Plw
