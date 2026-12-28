module

public import SingmasterPascalAndErdosMoserSystems.SpmCriticalCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- A real critical point of the lower column whose image is a
regular value of the higher column, over the complex numbers. -/
theorem separated_mark {k l : ℕ} (hk : 2 ≤ k) (hl : k < l) :
    ∃ x : ℝ, 0 < x ∧ x < k-1 ∧
      (descPochhammer ℝ k).derivative.eval x = 0 ∧
      ∀ y : ℂ, curveEq k l x y → (descPochhammer ℂ l).derivative.eval y ≠ 0 := by
  obtain ⟨i,hi,h⟩ := peak_escape hk hl
  have p := peak_open hi
  have e : (i:ℝ)+2 ≤ k := by exact_mod_cast (show i+2 ≤ k by omega)
  refine ⟨peak k i, (Nat.cast_nonneg _).trans_lt p.1, by linarith,
    peak_derivative hi, ?_⟩
  intro y hy dy
  obtain ⟨j,hj,rfl⟩ := critical_exhaust (by omega : 2 ≤ l) dy
  have eh := (curve_at_peaks _ _ _ _).mp hy
  apply (h j hj).ne
  rw [← abs_signed, ← abs_signed, eh]

/-- Bookkeeping for the marked binary form. The two upper inputs express
the degree drop and comparison of the two integer coordinates. -/
theorem marked_gap {k l : ℕ} (hk : 2 ≤ k) (hl : k < l)
    {X Y R U V W : ℝ}
    (est : (l - 1 - ((l : ℝ)-k)/(2*k)) * Y ≤ R + U)
    (drop : R ≤ (k-1)*X + V) (cmp : k*X ≤ l*Y + W) :
    Y ≤ (2*k*(U+V) + 2*(k-1)*W) / ((l : ℝ)-k) := by
  have p : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have q : (k : ℝ) < l := by exact_mod_cast hl
  have u : (2:ℝ)*k ≠ 0 := by linarith
  apply (le_div_iff₀ (by linarith : 0 < (l:ℝ)-k)).mpr
  have a := mul_le_mul_of_nonneg_left (est.trans (add_le_add_left drop U))
    (show 0 ≤ 2*(k : ℝ) by linarith)
  have b := mul_le_mul_of_nonneg_left cmp (sub_nonneg.mpr p)
  rw [← mul_assoc, mul_sub, mul_div_cancel₀ _ u] at a
  linarith

end Spm
