import ErdosHajnalBlockadesAndSixVertexSystems.EhbALexPower
import ErdosHajnalBlockadesAndSixVertexSystems.EhbAConstants
import ErdosHajnalBlockadesAndSixVertexSystems.EhbAExponent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type} {H : SimpleGraph U} {c C : ℝ} {N : ℕ}

/-- A strict violation of a power estimate dominates any fixed prefactor
on sufficiently high powers. -/
theorem amplify_loss {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hlt : y < x) (hC : 0 < C)
    (N : ℕ) : ∃ k : ℕ, N < k ∧ y ^ k < C * x ^ k := by
  have h := (div_lt_one hx).mpr hlt
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hC h
  let k := m + N + 1
  refine ⟨k, by unfold k; omega, ?_⟩
  have hl := (pow_le_pow_of_le_one (div_nonneg hy hx.le) h.le
    (show m ≤ k by unfold k; omega)).trans_lt hm
  rw [div_pow] at hl
  exact (div_lt_iff₀ (pow_pos hx _)).mp hl

/-- For prime patterns the exponent itself survives removal of a prefactor
and cutoff, by taking lexicographic powers of any violating host. -/
theorem prime_scaled_exact (hp : IsPrime H) (hs : ScaledEH H c C N) : HasEHWith H c := by
  refine ehWith_iff_num.mpr ⟨hs.1, ?_⟩
  intro V inst G hf
  by_cases ht : Fintype.card V ≤ 1
  · have hle := small_order_power G ht 1
    rw [pow_one] at hle
    apply le_trans _ (Nat.cast_le.mpr hle)
    rcases Nat.eq_zero_or_pos (Fintype.card V) with hz | hn
    · rw [hz, Nat.cast_zero, Real.zero_rpow hs.1.ne']
    · rw [le_antisymm ht hn, Nat.cast_one, Real.one_rpow]
  have hn : 2 ≤ Fintype.card V := by omega
  by_contra! hlt
  obtain ⟨k, hk, hl⟩ := amplify_loss (by positivity) (by positivity) hlt hs.2.1 N
  obtain ⟨J, he, hfree⟩ := lex_power_hom G k (by omega)
  have hN : N ≤ Fintype.card V ^ k := hk.le.trans
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn k))
  have h := hs.2.2 _ hN J (hfree _ H hp hf)
  rw [he, Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
    mul_comm (k : ℝ), Real.rpow_mul_natCast (by positivity)] at h
  exact hl.not_ge h

theorem prime_scaled_iff (hp : IsPrime H) :
    (∃ C N, ScaledEH H c C N) ↔ HasEHWith H c :=
  ⟨fun ⟨_, _, hs⟩ => prime_scaled_exact hp hs, fun h => ⟨1, 0, scaled_at_one.mpr h⟩⟩

theorem prime_scaled_bound [Fintype V] {G : SimpleGraph V}
    (hp : IsPrime H) (hf : InducedFree H G) (hn : 1 < Fintype.card V)
    (hs : ScaledEH H c C N) :
    c ≤ Real.log (homNum G) / Real.log (Fintype.card V) :=
  eh_exponent_bound (prime_scaled_exact hp hs) hf hn

end Ehb
