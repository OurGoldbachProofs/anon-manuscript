import ListEdgeColoringPfaffianAndBurnsideSystems.LecCompleteNormalize
import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Complete

variable {d : ℕ}

theorem palette_parity (u : ℤˣ) (hd : Odd d) : u ^ (d + 1) = 1 := by
  obtain ⟨n, hn⟩ := hd
  rw [show d + 1 = 2 * (n + 1) by omega, pow_mul, Int.units_sq, one_pow]

theorem local_sign (c : Coloring d) :
    Sign.vertexSign c.property = Equiv.Perm.sign (palette c) ^ (d + 1) *
      ∏ i, Equiv.Perm.sign ((normalize c).row i) := by
  rw [Sign.vertexSign, Fintype.prod_option]
  simp_rw [row_palette, map_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← mul_assoc, pow_succ']
  rfl

theorem sign_weight (hd : Odd d) (c : Coloring d) :
    Sign.unitQ (Sign.vertexSign c.property) = (Rounds.weight (normalize c) : ℚ) := by
  rw [local_sign, palette_parity _ hd, one_mul]
  unfold Rounds.weight Sign.unitQ
  simp

theorem color_sum (hd : Odd d) :
    (∑ c : Coloring d, Sign.unitQ (Sign.vertexSign c.property)) =
    (d.factorial : ℚ) * Rounds.signed (Fin d) := by
  calc
    _ = ∑ z : Equiv.Perm (Fin d) × Rounds (Fin d), (Rounds.weight z.2 : ℚ) :=
      Fintype.sum_equiv (splitColor d) _ _ (sign_weight hd)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change (∑ _ : Equiv.Perm (Fin d), ∑ r : Rounds (Fin d), (Rounds.weight r : ℚ)) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul, Rounds.signed, Int.cast_sum]

def pairing (hd : Odd d) : Fin ((d + 1) / 2) × Bool ≃ Option (Fin d) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_bool]
    obtain ⟨n, hn⟩ := hd
    omega)

/-- Exact rational E-grid coefficient for the increasing port order. -/
theorem line_signed (hd : Odd d) :
    (Sign.linePoly (flags d)).coeff (Sign.profile (Edge d) d) =
      Sign.unitQ (Sign.parity d ^ ((d + 1) / 2)) *
        ((d.factorial : ℚ) * Rounds.signed (Fin d)) := by
  rw [Sign.line_coefficient (pairing hd) _ hd.pos, Fintype.card_fin, color_sum hd]

theorem ordered_signed {B : Type} [Fintype B] (J : B × Bool ≃ Option (Fin d))
    (hd : Odd d) :
    Sign.ordered J (flags d) =
      Sign.unitQ (Sign.flagSign J (flags d)) *
        ((d.factorial : ℚ) * Rounds.signed (Fin d)) := by
  rw [← color_sum hd, Sign.ordered, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Sign.vertexSign_eq J c.property, map_mul, ← mul_assoc, ← map_mul, Int.units_mul_self,
    map_one, one_mul]

end Lec.Complete
