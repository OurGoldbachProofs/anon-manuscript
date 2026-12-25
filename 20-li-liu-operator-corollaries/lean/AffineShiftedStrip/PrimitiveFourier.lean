import AffineShiftedStrip.CharacterAverage

namespace AffineShiftedStrip.Sieve
open Finset ComplexConjugate
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

/-- Parseval with injective sampling of columns, without extending coefficients by hand. -/
theorem parseval {I J : Type*} [Fintype I] [Fintype J] (A : I → J → ℂ) (c : ℝ)
    (orth : ∀ i j, (∑ t, A i t * conj (A j t)) = if i = j then (c : ℂ) else 0)
    (a : I → ℂ) :
    (∑ t, ‖∑ i, a i * A i t‖ ^ 2) = c * ∑ i, ‖a i‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  conv_lhs =>
    enter [2,j,2,t]
    rw [mul_mul_mul_comm]
  simp only [← mul_sum, orth]
  simp
  ring

theorem additiveParseval {I V : Type*} [Fintype I] [AddCommGroup V] [Fintype V]
    {x : I → V} (hx : Function.Injective x) (a : I → ℂ) :
    (∑ ψ : AddChar V ℂ, ‖∑ i, a i * ψ (x i)‖ ^ 2) =
    (Fintype.card V : ℝ) * ∑ i, ‖a i‖ ^ 2 := by
  refine parseval (fun i (ψ : AddChar V ℂ) => ψ (x i)) _ ?_ _
  intro i j
  simp only [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, AddChar.sum_apply_eq_ite,
    add_neg_eq_zero, hx.eq_iff, Complex.ofReal_natCast]

variable {R : Type*} [CommRing R]

/-- The character is nontrivial on the kernel of reduction modulo
each nonzero principal ideal. For polynomial quotients these are all ideals. -/
def Primitive (χ : MulChar R ℂ) : Prop :=
  ∀ d : R, d ≠ 0 → ∃ u : Rˣ, d ∣ (u:R)-1 ∧ χ u ≠ 1

variable [Fintype R] {χ : MulChar R ℂ} {ψ : AddChar R ℂ}

theorem nonunit_gauss (hχ : Primitive χ) (ψ : AddChar R ℂ) {a : R} (ha : ¬IsUnit a) :
    gaussSum χ (ψ.mulShift a) = 0 := by
  have hin : ¬Function.Injective (fun x : R => a*x) := by
    intro h
    obtain ⟨b,hb⟩ := Finite.surjective_of_injective h 1
    exact ha (IsUnit.of_mul_eq_one b hb)
  unfold Function.Injective at hin
  push Not at hin
  obtain ⟨x,y,h,ne⟩ := hin
  obtain ⟨u,⟨b,hb⟩,hu⟩ := hχ (x-y) (sub_ne_zero.mpr ne)
  have he : a * (u:R) = a := by
    have hz : a * ((u:R) - 1) = 0 := by rw [hb,← mul_assoc,mul_sub,h,sub_self,zero_mul]
    rwa [mul_sub,mul_one,sub_eq_zero] at hz
  have hs : (ψ.mulShift a).mulShift (u:R) = ψ.mulShift a := by
    ext t
    simp only [AddChar.mulShift_apply, ← mul_assoc, he]
  have hm := gaussSum_mulShift χ (ψ.mulShift a) u
  rw [hs] at hm
  exact eq_zero_of_mul_eq_self_left hu hm

theorem primitive_gauss (hχ : Primitive χ) (ψ : AddChar R ℂ) (a : R) :
    gaussSum χ (ψ.mulShift a) = conj (χ a) * gaussSum χ ψ := by
  by_cases h : IsUnit a
  · obtain ⟨u,rfl⟩ := h
    rw [gaussSum_mulShift_eq]
    exact congrArg (· * gaussSum χ ψ) (MulChar.star_apply' χ u).symm
  rw [nonunit_gauss hχ ψ h,χ.map_nonunit h,map_zero,zero_mul]

theorem gaussParseval (χ : MulChar R ℂ) (hψ : ψ.IsPrimitive) :
    (∑ a : R, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2) =
      (Fintype.card R : ℝ) * ∑ x, ‖χ x‖ ^ 2 := by
  refine parseval (fun x a : R => ψ (a*x)) _ ?_ χ
  intro x y
  simp only [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg,
    ← mul_sub, AddChar.sum_mulShift _ hψ, sub_eq_zero, Nat.cast_ite,
    Nat.cast_zero, Complex.ofReal_natCast]

theorem gauss_norm_sq (hχ : Primitive χ) (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ ^ 2 = Fintype.card R := by
  have h := gaussParseval χ hψ
  simp only [primitive_gauss hχ, RCLike.norm_conj, norm_mul, mul_pow, ← sum_mul] at h
  have pos : 0 < ∑ x, ‖χ x‖ ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨1,mem_univ _,by simp⟩
  exact mul_left_cancel₀ pos.ne' (h.trans (mul_comm _ _))

theorem Primitive.inv (hχ : Primitive χ) : Primitive χ⁻¹ := by
  intro d hd
  obtain ⟨u,hu,he⟩ := hχ d hd
  refine ⟨u,hu,fun h => he ?_⟩
  rw [← MulChar.star_apply'] at h
  simpa using congrArg star h

theorem to_units {M : Type*} [AddCommMonoid M] (f : R → M)
    (h : ∀ a : R, ¬IsUnit a → f a = 0) :
    (∑ u : Rˣ, f u) = ∑ x, f x :=
  Fintype.sum_of_injective Units.val Units.val_injective _ _
    (fun a ha => h a fun ⟨u,hu⟩ => ha ⟨u,hu⟩) fun _ => rfl

theorem gauss_factor {I : Type*} [Fintype I] (hχ : Primitive χ) (hψ : ψ.IsPrimitive)
    (x : I → R) (a : I → ℂ) :
    (Fintype.card R : ℝ) * ‖∑ i, a i * χ (x i)‖ ^ 2 =
      ‖∑ u : Rˣ, (∑ i, a i * ψ (x i * u)) * conj (χ u)‖ ^ 2 := by
  have he : (∑ u : Rˣ, (∑ i, a i * ψ (x i * u)) * conj (χ u)) =
      gaussSum χ⁻¹ ψ * ∑ i, a i * χ (x i) := by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have hf := primitive_gauss hχ.inv ψ (x i)
    have hi (z : R) : conj (χ⁻¹ z) = χ z := (MulChar.star_apply' χ⁻¹ z).trans (by rw [inv_inv])
    rw [hi] at hf
    rw [show gaussSum χ⁻¹ ψ * (a i * χ (x i)) =
        a i * (χ (x i) * gaussSum χ⁻¹ ψ) by ring, ← hf, gaussSum, mul_sum]
    rw [← to_units (R := R) _ (fun t ht => by rw [MulChar.map_nonunit _ ht,zero_mul,mul_zero])]
    refine sum_congr rfl fun u _ => ?_
    rw [AddChar.mulShift_apply, ← MulChar.star_apply', ← starRingEnd_apply]
    ring
  rw [he,norm_mul,mul_pow,gauss_norm_sq hχ.inv hψ]

variable [Fintype (MulChar R ℂ)]

theorem unitParseval (a : Rˣ → ℂ) :
    (∑ χ : MulChar R ℂ, ‖∑ u : Rˣ, a u * conj (χ u)‖ ^ 2) =
      (Nat.card Rˣ : ℝ) * ∑ u, ‖a u‖ ^ 2 := by
  refine parseval (fun u : Rˣ => fun χ : MulChar R ℂ => conj (χ u)) _ ?_ _
  intro i j
  have h := PrimeLayers.pair_orthogonality (1:R) (j:R) (i:R) i.isUnit
  simp only [map_one, one_mul, Units.val_inj] at h
  simp only [starRingEnd_self_apply, Complex.ofReal_natCast]
  exact (sum_congr rfl (fun χ _ => mul_comm _ _)).trans h

/-- No conductor weight is needed because the ratio of units to residues is at most one. -/
theorem unitBessel {I : Type*} [Fintype I] (hψ : ψ.IsPrimitive) (x : I → R) (a : I → ℂ) :
    (∑ χ : MulChar R ℂ with Primitive χ, ‖∑ i, a i * χ (x i)‖ ^ 2) ≤
      ∑ u : Rˣ, ‖∑ i, a i * ψ (x i * u)‖ ^ 2 := by
  let A (u : Rˣ) := ∑ i, a i * ψ (x i * u)
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card R:ℝ) by positivity)
  rw [mul_sum]
  calc
    _ = ∑ χ : MulChar R ℂ with Primitive χ, ‖∑ u, A u * conj (χ u)‖ ^ 2 :=
      sum_congr rfl fun χ h => gauss_factor (mem_filter.mp h).2 hψ x a
    _ ≤ ∑ χ : MulChar R ℂ, ‖∑ u, A u * conj (χ u)‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ ≤ _ := by
      rw [unitParseval, Nat.card_eq_fintype_card]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (Fintype.card_le_of_injective _ Units.val_injective)) (sum_nonneg fun _ _ => sq_nonneg _)

end
end AffineShiftedStrip.Sieve
