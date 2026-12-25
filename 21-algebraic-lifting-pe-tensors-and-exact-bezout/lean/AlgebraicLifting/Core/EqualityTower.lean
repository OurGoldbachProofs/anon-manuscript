import AlgebraicLifting.Core.EqualityFamily

/-! Passage from an intermediate field to admissible affine coordinates.
The identity matrix always supplies an example in a proper extension. -/

noncomputable section
namespace AlgebraicLifting.Core.Equality
open scoped Classical

variable (F L K : Type) [Field F] [Field L] [Field K]
  [Fintype L] [Fintype K]
  [Algebra F L] [Algebra F K] [Algebra L K] [IsScalarTower F L K]
  {h e s : ℕ}

theorem tower_dvd (hh : h ∣ (Fintype.card K - 1) / (Fintype.card L - 1)) :
    h ∣ Fintype.card K - 1 ∧ Fintype.card L - 1 ∣ step K h := by
  have hd : Fintype.card L - 1 ∣ Fintype.card K - 1 := by
    rw [Module.card_eq_pow_finrank (K := L) (V := K)]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  have he := (Nat.dvd_div_iff_mul_dvd hd).mp hh
  have hf : h ∣ Fintype.card K - 1 := dvd_trans (Nat.dvd_mul_left _ _) he
  exact ⟨hf, (Nat.dvd_div_iff_mul_dvd hf).mpr (by rwa [mul_comm])⟩

theorem subfield_tag (hh : h ∣ (Fintype.card K - 1) / (Fintype.card L - 1))
    (u : L) (hu : u ≠ 0) : algebraMap L K u ^ step K h = 1 := by
  obtain ⟨m,hm⟩ := (tower_dvd L K hh).2
  rw [hm, pow_mul, ← map_pow, FiniteField.pow_card_sub_one_eq_one _ hu, map_one, one_pow]

variable {ι : Type} [Fintype ι]

theorem admissible_of_subfield (hh : h ∣ (Fintype.card K - 1) / (Fintype.card L - 1))
    (B : Matrix ι ι L) (r : ι → L) (hr : ∀ (u : ι → F) i, affine F B r u i ≠ 0) :
    Admissible F (B.map (algebraMap L K)) (algebraMap L K ∘ r) h := by
  intro u i
  have he : affine F (B.map (algebraMap L K)) (algebraMap L K ∘ r) u i =
      algebraMap L K (affine F B r u i) := by
    simp only [affine, Pi.add_apply, map_add, RingHom.map_mulVec, Function.comp_apply]
    rw [show algebraMap F K ∘ u = algebraMap L K ∘ algebraMap F L ∘ u from
      funext fun j => IsScalarTower.algebraMap_apply F L K (u j)]
  rw [he]
  exact ⟨(map_ne_zero_iff (algebraMap L K) (algebraMap L K).injective).mpr (hr u i),
    subfield_tag L K hh _ (hr u i)⟩

variable [Fintype F] [DecidableEq ι]

theorem tower_equality (hh : h ∣ (Fintype.card K - 1) / (Fintype.card L - 1))
    (B : Matrix ι ι L) (r : ι → L) (D : (ι → Tag K h) → ι → Kˣ)
    (hB : IsUnit B.det) (hD : ∀ a, labels h (D a) = a)
    (hr : ∀ (u : ι → F) i, affine F B r u i ≠ 0) :
    let M := B.map (algebraMap L K)
    let v := algebraMap L K ∘ r
    Fintype.card (ι → Tag K h) = h ^ Fintype.card ι ∧
    (∀ a, Fintype.card {x : zeros F M v D // rootLabel F M v D x = a} =
      Fintype.card F ^ Fintype.card ι) ∧
    Fintype.card (zeros F M v D) = (h * Fintype.card F) ^ Fintype.card ι := by
  have hm : IsUnit (B.map (algebraMap L K)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hB.map _
  have ha := admissible_of_subfield F L K hh B r hr
  have hd := (tower_dvd L K hh).1
  exact ⟨by rw [Fintype.card_fun, tag_card hd], fiber_size F _ _ D hm hD ha,
    total_size F _ _ D hd hm hD ha⟩

/-- Existence for every suitable divisor in a tower of degrees `e` and `s`. -/
theorem prime_power_family (ι : Type) [Fintype ι] [DecidableEq ι]
    (he : 2 ≤ e) (hL : Fintype.card L = Fintype.card F ^ e)
    (hK : Fintype.card K = Fintype.card F ^ (e * s))
    (hh : h ∣ (Fintype.card F ^ (e * s) - 1) / (Fintype.card F ^ e - 1)) :
    ∃ (v : ι → K) (D : (ι → Tag K h) → ι → Kˣ), (∀ a, labels h (D a) = a) ∧
      Fintype.card (ι → Tag K h) = h ^ Fintype.card ι ∧
      (∀ a, Fintype.card {x : zeros F 1 v D // rootLabel F 1 v D x = a} =
        Fintype.card F ^ Fintype.card ι) ∧
      Fintype.card (zeros F 1 v D) = (h * Fintype.card F) ^ Fintype.card ι := by
  have hs : ¬ Function.Surjective (algebraMap F L) := by
    intro hsur
    have hle := Fintype.card_le_of_surjective _ hsur
    rw [hL] at hle
    have hlt := Nat.pow_lt_pow_right (Fintype.one_lt_card (α := F)) (show 1 < e from he)
    rw [pow_one] at hlt
    exact hlt.not_ge hle
  unfold Function.Surjective at hs
  push Not at hs
  obtain ⟨z,hz⟩ := hs
  have hr : ∀ (u : ι → F) i, affine F 1 (fun _ => z) u i ≠ 0 := by
    intro u i
    rw [affine, Matrix.one_mulVec, Pi.add_apply, Function.comp_apply]
    intro hzero
    exact hz (-(u i)) (by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hzero).symm)
  obtain ⟨D,hD⟩ := representatives ι K h
  rw [← hK, ← hL] at hh
  refine ⟨algebraMap L K ∘ (fun _ => z), D, hD, ?_⟩
  have ht := tower_equality F L K hh 1 _ D (by simp) hD hr
  dsimp only at ht
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at ht
  exact ht

end AlgebraicLifting.Core.Equality
