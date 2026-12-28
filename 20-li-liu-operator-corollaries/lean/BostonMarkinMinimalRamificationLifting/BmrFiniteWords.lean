import BostonMarkinMinimalRamificationLifting.BmrCoefficientTable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {ι R : Type} {c : ℕ}

theorem short_finite [Finite ι] (c : ℕ) : Finite (ShortWord ι c) := by
  let f : (Σ k : Fin (c+1), Fin k.val → ι) → ShortWord ι c :=
    fun ⟨k,v⟩ => ⟨List.ofFn v,by simp; omega⟩
  apply Finite.of_surjective f
  rintro ⟨w,hw⟩
  refine ⟨⟨⟨w.length,by omega⟩,w.get⟩,Subtype.ext ?_⟩
  exact List.ofFn_get w

instance magnusFinite [CommRing R] [Finite R] [Finite ι] : Finite (Magnus R ι c) := by
  have := short_finite (ι := ι) c
  exact Finite.of_injective _ (tableEquiv R ι c).injective

theorem magnus_card [CommRing R] [Finite ι] :
    Nat.card (Magnus R ι c) = Nat.card R ^ Nat.card (ShortWord ι c) := by
  have := short_finite (ι := ι) c
  rw [Nat.card_congr (tableEquiv R ι c), Nat.card_fun]

end BostonMarkinMinimalRamificationLifting

end
