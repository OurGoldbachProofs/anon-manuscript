module

public import QuarticAndSexticTwistsMordell.QstQuarticMaps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

lemma qTwo : padicValRat 2 2 = 1 := by
  simpa using padicValRat.self (p := 2) (by decide)

lemma qDifferent {D x y : ℚ} (h : (qCurve D).Nonsingular x y)
    (hx : x ≠ 0) (hne : 2 * padicValRat 2 x ≠ padicValRat 2 D) :
    y ≠ 0 ∧ x ^ 2 + D ≠ 0 := by
  have e : padicValRat 2 (x ^ 2) ≠ padicValRat 2 D := by simpa using hne
  constructor
  · intro hy
    have hy' := qEquation h
    rw [hy, zero_pow (by decide), eq_comm, mul_eq_zero] at hy'
    exact e (congrArg _ (sub_eq_zero.mp (hy'.resolve_left hx)))
  · intro h0
    rw [eq_neg_of_add_eq_zero_left h0, padicValRat.neg] at e
    exact e rfl

lemma qDxVal {D x y : ℚ} (h : (qCurve D).Nonsingular x y) (hy : y ≠ 0) (hp : x ^ 2 + D ≠ 0) :
    padicValRat 2 (qDX D x y) = 2 * padicValRat 2 (x ^ 2 + D) -
      (2 + padicValRat 2 x + padicValRat 2 (x ^ 2 - D)) := by
  obtain ⟨hx, hm⟩ := qNonzero h hy
  have hv : padicValRat 2 4 = 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow, qTwo]
    norm_num
  unfold qDX
  rw [padicValRat.div (pow_ne_zero _ hp) (mul_ne_zero (by norm_num) (pow_ne_zero _ hy)),
    padicValRat.mul (by norm_num : (4 : ℚ) ≠ 0) (pow_ne_zero _ hy), qEquation h,
    padicValRat.mul hx hm, padicValRat.pow, hv]
  push_cast
  ring

lemma qEscape {D x y : ℚ} (hD : D ≠ 0) (h : (qCurve D).Nonsingular x y)
    (hx : x ≠ 0) (hne : 2 * padicValRat 2 x ≠ padicValRat 2 D) :
    ∃ u v : ℚ, ∃ h' : (qCurve D).Nonsingular u v,
      2 • Point.some x y h = Point.some u v h' ∧ u ≠ 0 ∧
      2 * padicValRat 2 u < padicValRat 2 D ∧ padicValRat 2 u < padicValRat 2 x := by
  obtain ⟨hy, hp⟩ := qDifferent h hx hne
  have hm := (qNonzero h hy).2
  obtain ⟨h', he⟩ := qDouble h hy
  refine ⟨_, _, h', he, div_ne_zero (pow_ne_zero _ hp) (by positivity), ?_⟩
  have hv := qDxVal h hy hp
  have hx2 := pow_ne_zero 2 hx
  rw [sub_eq_add_neg (x ^ 2) D] at hm hv
  rw [padicValRat.add_eq_min hp hx2 hD (by simpa using hne),
    padicValRat.add_eq_min hm hx2 (neg_ne_zero.mpr hD) (by simpa using hne),
    padicValRat.neg, padicValRat.pow] at hv
  push_cast at hv
  omega

noncomputable def qScore {D : ℚ} : (qCurve D).Point → ℤ
  | .zero => padicValRat 2 D
  | .some x _ _ => if x = 0 then padicValRat 2 D else 2 * padicValRat 2 x

lemma qBalance {D x y : ℚ} (hD : D ≠ 0) (h : (qCurve D).Nonsingular x y)
    (hx : x ≠ 0) (ht : IsOfFinAddOrder (Point.some x y h)) :
    2 * padicValRat 2 x = padicValRat 2 D := by
  by_contra hne
  obtain ⟨u, v, h', he, hu, hv, _⟩ := qEscape hD h hx hne
  let P := Point.some x y h
  have hm : Point.some u v h' ∈ AddSubmonoid.multiples P :=
    (AddSubmonoid.mem_multiples_iff _ _).mpr ⟨2, he⟩
  let S := ht.finite_multiples.toFinset
  have hmem (Q : (qCurve D).Point) : Q ∈ S ↔ Q ∈ AddSubmonoid.multiples P :=
    Set.Finite.mem_toFinset _
  obtain ⟨Q, hQ, hmin⟩ := Finset.exists_min_image S qScore
    ⟨_, (hmem _).mpr hm⟩
  have hl := hmin _ ((hmem _).mpr hm)
  rw [qScore, ite_eq_right hu] at hl
  have hlt := lt_of_le_of_lt hl hv
  have hle := hmin (2 • Q) ((hmem _).mpr
    ((AddSubmonoid.multiples P).nsmul_mem ((hmem _).mp hQ) 2))
  cases Q with
  | zero => exact lt_irrefl _ hlt
  | some a b h0 =>
    by_cases ha : a = 0
    · simp [qScore, ha] at hlt
    rw [qScore, ite_eq_right ha] at hlt
    obtain ⟨w, z, h'', hz, hw, _, hv'⟩ := qEscape hD h0 ha hlt.ne
    rw [hz, qScore, ite_eq_right ha, qScore, ite_eq_right hw] at hle
    omega

lemma qImbalance {D x y : ℚ} (h : (qCurve D).Nonsingular x y) (hy : y ≠ 0)
    (hp : x ^ 2 + D ≠ 0) (hv : 2 * padicValRat 2 x = padicValRat 2 D) :
    2 * padicValRat 2 (qDX D x y) ≠ padicValRat 2 D := by
  obtain ⟨hx, hm⟩ := qNonzero h hy
  have he := qDxVal h hy hp
  have ha := padicValRat.min_le_padicValRat_add (p := 2) hp
  have hb : min (padicValRat 2 (x ^ 2)) (padicValRat 2 D) ≤ padicValRat 2 (x ^ 2 - D) := by
    rw [sub_eq_add_neg] at hm ⊢
    simpa only [padicValRat.neg] using padicValRat.min_le_padicValRat_add (p := 2) hm
  have hs : (x ^ 2 + D) + (x ^ 2 - D) = 2 * x ^ 2 := by ring
  have hc := padicValRat.min_le_padicValRat_add (p := 2)
    (ne_of_eq_of_ne hs (by positivity))
  have hd : 2 * x ^ 2 + -(x ^ 2 + D) = x ^ 2 - D := by ring
  have hf := padicValRat.min_le_padicValRat_add (p := 2) (ne_of_eq_of_ne hd hm)
  rw [hs, padicValRat.mul (by norm_num : (2 : ℚ) ≠ 0) (pow_ne_zero _ hx), qTwo] at hc
  rw [hd, padicValRat.mul (by norm_num : (2 : ℚ) ≠ 0) (pow_ne_zero _ hx), qTwo,
    padicValRat.neg] at hf
  simp only [padicValRat.pow, Nat.cast_ofNat] at ha hb hc hf
  omega

lemma qTorsionTest {D x y : ℚ} (hD : D ≠ 0) (h : (qCurve D).Nonsingular x y) :
    IsOfFinAddOrder (Point.some x y h) ↔ y = 0 ∨ x ^ 2 + D = 0 := by
  constructor
  · intro ht
    by_contra! bad
    obtain ⟨hy, hp⟩ := bad
    obtain ⟨h', he⟩ := qDouble h hy
    have hs : IsOfFinAddOrder (Point.some _ _ h') := he ▸ ht.nsmul (n := 2)
    have hu : qDX D x y ≠ 0 := div_ne_zero (pow_ne_zero _ hp) (by positivity)
    exact qImbalance h hy hp (qBalance hD h (qNonzero h hy).1 ht) (qBalance hD h' hu hs)
  · rintro (hy | hp)
    · exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, qDoubleZero h hy⟩
    by_cases hy : y = 0
    · exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, qDoubleZero h hy⟩
    obtain ⟨h', he⟩ := qDouble h hy
    have hX : qDX D x y = 0 := by simp [qDX, hp]
    have hY := qEquation h'
    rw [hX, zero_mul, sq_eq_zero_iff] at hY
    apply IsOfFinAddOrder.of_nsmul (n := 2) _ (by decide)
    rw [he]
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, qDoubleZero h' hY⟩

end QuarticAndSexticTwistsMordell
