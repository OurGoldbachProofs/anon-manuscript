import ErdosHajnalBlockadesAndSixVertexSystems.EhbAPowers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U : Type} {H : SimpleGraph U} {c C : ℝ} {k m N : ℕ}

/-- One may instead use a prefactor and an order cutoff. -/
def ScaledEH (H : SimpleGraph U) (c C : ℝ) (N : ℕ) : Prop :=
  0 < c ∧ 0 < C ∧ ∀ (n : ℕ), N ≤ n → ∀ G : SimpleGraph (Fin n), InducedFree H G →
    C * (n : ℝ) ^ c ≤ homNum G

theorem scaled_at_one : ScaledEH H c 1 0 ↔ HasEHWith H c := by
  constructor
  · rintro ⟨hc, _, h⟩
    refine ⟨hc, fun n G hf => ?_⟩
    obtain ⟨s, hs, he⟩ := homNum_attained G
    exact ⟨_, hs, by simpa only [one_mul, he] using h n (Nat.zero_le _) G hf⟩
  · intro h
    refine ⟨h.1, zero_lt_one, fun n _ G hf => ?_⟩
    simpa only [one_mul, Fintype.card_fin] using (ehWith_iff_num.mp h).2 G hf

theorem absorb_scale {n d : ℕ} (hc : 0 < c) (hC : 0 < C) (hk : 0 < k)
    (hck : c⁻¹ ≤ k) (hm : C⁻¹ ≤ (2 : ℝ) ^ m) (hn : 1 < n) (hd : 1 < d)
    (h : N ≤ n → C * (n : ℝ) ^ c ≤ d) :
    n ≤ d ^ ((max N m + 1) * k) := by
  by_cases hl : N ≤ n
  · rw [pow_mul]
    apply (reciprocal_iff_order hk).mp
    have he := (inv_le_comm₀ (by positivity : 0 < (k : ℝ)) hc).mpr hck
    have hm' : 2 ^ m ≤ d ^ max N m :=
      (Nat.pow_le_pow_left (show 2 ≤ d from hd) m).trans
        (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    rw [pow_succ, Nat.cast_mul]
    calc
      _ ≤ (n : ℝ) ^ c := Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hn.le) he
      _ ≤ C⁻¹ * d := (le_inv_mul_iff₀ hC).mpr (h hl)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hm.trans (by exact_mod_cast hm')) (by positivity)
  · have he : N ≤ (max N m + 1) * k :=
      (le_max_left N m).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hk))
    exact (le_of_not_ge hl).trans (Nat.lt_two_pow_self.le.trans
      ((Nat.pow_le_pow_left (show 2 ≤ d from hd) N).trans
        (Nat.pow_le_pow_right (by omega) he)))

theorem scaled_to_with (h : ScaledEH H c C N) (hk : 0 < k)
    (hck : c⁻¹ ≤ k) (hm : C⁻¹ ≤ (2 : ℝ) ^ m) :
    HasEHWith H (((max N m + 1) * k : ℕ) : ℝ)⁻¹ := by
  have hp : 0 < (max N m + 1) * k := by positivity
  refine ⟨by positivity, fun n G hf => ?_⟩
  obtain ⟨s, hs, he⟩ := homNum_attained G
  refine ⟨s, hs, ?_⟩
  rw [he, reciprocal_iff_order hp]
  by_cases hn : n ≤ 1
  · have hsmall := small_order_power G (by simpa only [Fintype.card_fin] using hn)
      ((max N m + 1) * k)
    rwa [Fintype.card_fin] at hsmall
  · have hd := homNum_two G (by rw [Fintype.card_fin]; omega)
    exact absorb_scale h.1 h.2.1 hk hck hm (lt_of_not_ge hn) hd (fun hN => h.2.2 _ hN G hf)

theorem eh_iff_scaled : HasEH H ↔ ∃ c C N, ScaledEH H c C N := by
  constructor
  · rintro ⟨c, h⟩
    exact ⟨_, 1, 0, scaled_at_one.mpr h⟩
  · rintro ⟨c, C, N, h⟩
    obtain ⟨k, hk⟩ := exists_nat_gt c⁻¹
    obtain ⟨m, hm⟩ := exists_nat_gt C⁻¹
    have hk' : 0 < k := Nat.cast_pos.mp ((inv_pos.mpr h.1).trans hk)
    have hm' : m < 2 ^ m := Nat.lt_two_pow_self
    exact ⟨_, scaled_to_with h hk' hk.le (hm.le.trans (by exact_mod_cast hm'.le))⟩

end Ehb
