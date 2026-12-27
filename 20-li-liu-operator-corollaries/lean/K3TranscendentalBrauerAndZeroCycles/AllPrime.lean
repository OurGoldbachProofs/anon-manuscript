import K3TranscendentalBrauerAndZeroCycles.CyclicLocalField
import K3TranscendentalBrauerAndZeroCycles.Separation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace K3TranscendentalBrauerAndZeroCycles
namespace Family

variable {ℓ : ℕ} [Fact ℓ.Prime] (D : Data ℓ) (L : List ℕ)

/-- The same denominator is detected by an integral norm and by a field norm
in the opposite Kummer symbol, with all field elements allowed. -/
theorem field_norm_test (P : Adeles D L) (j : Branch ℓ) (n : ℕ) :
    (n • pairing D L P = 0 ↔
      ∃ x : Extension D j, Algebra.norm ℚ_[D.r] x = ((D.r : ℚ_[D.r])^L.length)^n) ∧
    (n • pairing D L P = 0 ↔
      ∃ y, orderNorm D y = ((mark D j : ℤ_[D.r])^L.length)^n) := by
  rw [pairing_value, ← fraction_nat,← map_nsmul,nsmul_eq_mul,← Nat.cast_mul,
    map_eq_zero_iff _ (fraction_injective ℓ),ZMod.natCast_eq_zero_iff,← pow_mul,
    norm_at_conductor,← pow_mul,exact_norm,mul_comm n]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem exact_period (P : Adeles D L) (h : ¬ℓ ∣ L.length) (n : ℕ) :
    n • pairing D L P = 0 ↔ ℓ ∣ n := by
  rw [pairing_value,← fraction_nat,← map_nsmul,nsmul_eq_mul,← Nat.cast_mul,
    map_eq_zero_iff _ (fraction_injective ℓ),ZMod.natCast_eq_zero_iff,
    (Fact.out : ℓ.Prime).dvd_mul,or_iff_left h]

theorem constant_eval (P : Adeles D L) (j : Branch ℓ) :
    onBranch D L D.r j = pairing D L P := by
  rw [pairing_value,branch_formula,ite_eq_left rfl,ite_eq_right (mark_distinct D j),sub_zero]

theorem unified (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ D : Data ℓ, ∀ L : List ℕ,
      (Soluble D L ℚ ↔ ℓ ∣ L.length) ∧
      index (size D L) = (if ℓ ∣ L.length then 1 else ℓ) ∧
      Nonempty (Adeles D L) ∧
      (∀ P, pairing D L P = ↑(L.length / ℓ : ℚ)) ∧
      (∀ j, Module.finrank ℚ_[D.r] (Extension D j) = ℓ ∧
        IsGalois ℚ_[D.r] (Extension D j) ∧ IsCyclic (Extension D j ≃ₐ[ℚ_[D.r]] Extension D j) ∧
        (Soluble D L ℚ ↔ ∃ x : Extension D j, Algebra.norm ℚ_[D.r] x = (D.r : ℚ_[D.r])^L.length)) := by
  obtain ⟨d⟩ := parameters_exist ℓ
  exact ⟨d,fun l => ⟨exact_divisibility d l,sharp_index d l,adeles_exist d l,
    pairing_value d l,fun j => ⟨extension_dim d j,(cyclic d j).1,(cyclic d j).2,
      (exact_divisibility d l).trans (norm_at_conductor d j _).symm⟩⟩⟩

end Family
end K3TranscendentalBrauerAndZeroCycles
end
