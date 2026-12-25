import AlgebraicLifting.Intersection.FaceLeading
import AlgebraicLifting.Intersection.FaceSigns

/-! # Integral face weights from arbitrary valuations -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MixedVolume

variable {ι F : Type} [Fintype ι] [Field F]

theorem monomialSigns (A : ValuationSubring F) (x : ι → F) (hx : ∀ i, x i ≠ 0)
    (s : Finset (ι → ℕ)) :
    ∃ w : ι → ℤ, (∀ i, A.valuation (x i) = 1 ↔ w i = 0) ∧
    ∀ u ∈ s, (A.valuation (∏ i, x i ^ u i) = 1 ↔ orderAt w u = 0) ∧
      (A.valuation (∏ i, x i ^ u i) ≤ 1 ↔ 0 ≤ orderAt w u) := by
  classical
  let r (i : ι) := Units.mk0 (A.valuation (x i)) (A.valuation.ne_zero_iff.mpr (hx i))
  let v (i : ι) := Additive.ofMul (r i)
  let unit (i : ι) : ι → ℤ := Pi.single i (1 : ℤ)
  let exponent (u : ι → ℕ) (i : ι) : ℤ := u i
  obtain ⟨w,h⟩ := integralSigns v (Finset.univ.image unit ∪ s.image exponent)
  refine ⟨fun i => -w i,fun i => ?_,fun u hu => ?_⟩
  · have he := (h (unit i) (Finset.mem_union_left _
      (Finset.mem_image_of_mem unit (Finset.mem_univ i)))).1
    simpa [unit, Pi.single_apply, ite_smul, ite_mul, v, ofMul_eq_zero, Units.ext_iff,r] using he
  obtain ⟨he,hp⟩ := h (exponent u) (Finset.mem_union_right _
    (Finset.mem_image_of_mem exponent hu))
  let y := ∏ i, r i ^ u i
  have hs : ∑ i, exponent u i • v i = Additive.ofMul y := by
    simp only [y,ofMul_prod,ofMul_pow,v,exponent,natCast_zsmul]
  have ht : orderAt (fun i => -w i) u = -∑ i, exponent u i * w i := by
    simp [orderAt,exponent,mul_comm]
  have hy : (y : A.ValueGroup) = A.valuation (∏ i, x i ^ u i) := by
    change Units.coeHom _ y = _
    unfold y
    rw [map_prod,map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [map_pow,map_pow]; rfl
  rw [ht, neg_eq_zero,neg_nonneg,← he,← hy,hs,ofMul_eq_zero,Units.ext_iff,Units.val_one]
  refine ⟨Iff.rfl, ?_⟩
  rw [← not_lt,← not_lt,← hp,hs,← ofMul_one,Additive.ofMul_lt]
  exact not_congr (Units.val_lt_val (a := (1 : A.ValueGroupˣ)) (b := y))

theorem taggedSigns (A : ValuationSubring F) (z x : ι → F)
    (hz : ∀ i, z i ≠ 0) (hx : ∀ i, x i ≠ 0) (s : ι → Finset (ι → ℕ)) :
    ∃ w c : ι → ℤ, (∀ j, A.valuation (x j) = 1 ↔ w j = 0) ∧
      ∀ i, ∀ u ∈ s i,
        (A.valuation (z i * ∏ j, x j ^ u j) = 1 ↔ orderAt w u = c i) ∧
        (A.valuation (z i * ∏ j, x j ^ u j) ≤ 1 ↔ c i ≤ orderAt w u) := by
  classical
  let y : ι ⊕ ι → F := Sum.elim z x
  have hy : ∀ k, y k ≠ 0 := by rintro (i|i); exact hz i; exact hx i
  let tag (i : ι) (u : ι → ℕ) : ι ⊕ ι → ℕ := Sum.elim (Pi.single i 1) u
  obtain ⟨w,hw,h⟩ := monomialSigns A y hy (Finset.univ.biUnion fun i => (s i).image (tag i))
  refine ⟨w ∘ Sum.inr,fun i => -w (Sum.inl i),fun j => hw (Sum.inr j),fun i u hu => ?_⟩
  have ht := h (tag i u) (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ i, Finset.mem_image_of_mem (tag i) hu⟩)
  have he : (∏ k, y k ^ tag i u k) = z i * ∏ j, x j ^ u j := by
    rw [Fintype.prod_sum_type]
    simp [y,tag,Pi.single_apply,apply_ite]
  have ho : orderAt w (tag i u) = w (Sum.inl i) + orderAt (w ∘ Sum.inr) u := by
    rw [orderAt,Fintype.sum_sum_type]
    simp [tag,Pi.single_apply,apply_ite,orderAt]
  rw [he,ho] at ht
  dsimp only
  exact ⟨ht.1.trans (by omega),ht.2.trans (by omega)⟩

end AlgebraicLifting.Intersection
