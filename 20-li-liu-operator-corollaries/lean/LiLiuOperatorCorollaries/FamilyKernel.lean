import LiLiuOperatorCorollaries.TwoConductorCharacters

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section

/-- A conditional mean at the quotient n/m, normalized by the size
of a sign family (half the totient of N). -/
def oddFamilyKernel (N : ℕ) (s : ℂ) (n m : ZMod (2*N)) : ℂ :=
  (∑ χ : DirichletCharacter ℂ (2*N), signWeight N s χ * χ m⁻¹ * χ n) /
    ((N.totient : ℂ)/2)

theorem raw_family_difference {N : ℕ} (hN : 4 ≤ N) (hn : Even N)
    (n m : ℕ) (hu : n.Coprime (2*N)) (hm : m.Coprime (2*N)) :
    oddFamilyKernel N (-1) n m - oddFamilyKernel N 1 n m =
      2 * ((if (n : ZMod (2*N)) + m = N then (1:ℂ) else 0) -
        (if (n : ZMod (2*N)) - m = N then 1 else 0)) := by
  have : NeZero (2*N) := ⟨by omega⟩
  have unit := (ZMod.isUnit_iff_coprime m (2*N)).mpr hm
  have ho : Odd n := by
    have h := hu.of_dvd_right (dvd_mul_right 2 N)
    exact Nat.coprime_two_right.mp h
  let u := 1 + (N : ZMod (2*N))
  have h₂ := (ZMod.natCast_eq_zero_iff (2*N) (2*N)).mpr (dvd_refl _)
  push_cast at h₂
  have h₁ : (m : ZMod (2*N)) = -1 * (u * n) ↔ (n : ZMod (2*N)) + m = N := by
    rw [show u * n = (n : ZMod (2*N)) + N from two_shift_odd _ ho]
    constructor
    · intro h; linear_combination h - h₂
    · intro h; linear_combination h + h₂
  have h₀ : (m : ZMod (2*N)) = u * n ↔ (n : ZMod (2*N)) - m = N := by
    rw [show u * n = (n : ZMod (2*N)) + N from two_shift_odd _ ho]
    constructor <;> intro h <;> linear_combination -h - h₂
  have ht : (N.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < N)).ne'
  unfold oddFamilyKernel
  rw [← sub_div, ← Finset.sum_sub_distrib]
  calc
    _ = (∑ χ : DirichletCharacter ℂ (2*N),
        (χ (m : ZMod (2*N))⁻¹ * χ (-1 * (u * n)) -
         χ (m : ZMod (2*N))⁻¹ * χ (u * n)) / 2) / ((N.totient : ℂ)/2) := by
      congr 1
      apply Finset.sum_congr rfl
      intro χ _
      simp only [signWeight, u, map_mul]
      ring
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib,
        DirichletCharacter.sum_char_inv_mul_char_eq ℂ unit,
        DirichletCharacter.sum_char_inv_mul_char_eq ℂ unit, Nat.totient_two_mul_of_even hn]
      simp only [h₁, h₀]
      split_ifs <;> push_cast <;> field_simp <;> ring

end
