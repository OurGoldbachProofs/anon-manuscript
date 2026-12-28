import ErdosHajnalBlockadesAndSixVertexSystems.EhbBClassical
import ErdosHajnalBlockadesAndSixVertexSystems.EhbAPowers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- Select the square scale just below a given order. -/
theorem square_scale (h n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, 2^(((h+2)*k)^2) ≤ n ∧ n < 2^(((h+2)*(k+1))^2) := by
  have ex : ∃ i : ℕ, n < 2^(((h+2)*i)^2) := by
    have hm : n ≤ (h+2)*n := Nat.le_mul_of_pos_left _ (by omega)
    exact ⟨n,Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide)
      (hm.trans (Nat.le_pow (by decide))))⟩
  have e := Nat.find_spec ex
  have hp : Nat.find ex ≠ 0 := by
    intro h0
    rw [h0] at e
    simp at e
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [hk] at e
  exact ⟨k,le_of_not_gt (Nat.find_min ex (show k < Nat.find ex by omega)),e⟩

/-- Small orders use an arbitrary two-set. This avoids a multiplicative
loss in the global bound. -/
theorem eh_scale [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V} [Fintype V]
    (hf : InducedFree H G) (hn : 0 < Fintype.card V) :
    ∃ k : ℕ, Fintype.card V ≤ 2^(((Fintype.card U+2)*(2*k))^2) ∧
      2^k ≤ homNum G ^ 2 := by
  obtain ⟨k,hl,hu⟩ := square_scale (Fintype.card U) (Fintype.card V) hn
  by_cases h : k = 0 ∧ 2 ≤ Fintype.card V
  · refine ⟨1,hu.le.trans ?_,?_⟩
    · apply Nat.pow_le_pow_right (by decide)
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
    · rw [pow_one]
      exact (show 2 ≤ homNum G from homNum_two G h.2).trans (Nat.le_pow (by decide))
  refine ⟨k,?_,eh_hom_square hf hl⟩
  by_cases e : k = 0
  · simp only [e, Nat.mul_zero, zero_pow (by decide : 2 ≠ 0), pow_zero]
    omega
  · apply hu.le.trans
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _

theorem log_square_bound {n m : ℕ} (hn : 0 < n) (he : n ≤ 2^(m^2)) :
    Real.sqrt (Real.log n) ≤ (m : ℝ) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have h' : (n : ℝ) ≤ (2 : ℝ)^(m^2) := by exact_mod_cast he
  have h := Real.log_le_log (by positivity) h'
  rw [Real.log_pow, Nat.cast_pow] at h
  exact h.trans (mul_le_of_le_one_right (by positivity)
    ((Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)))

theorem power_from_square_scale {n h k t : ℕ} (hn : 0 < n)
    (hu : n ≤ 2^(((h+2)*(2*k))^2)) (hl : 2^k ≤ t^2) :
    (2:ℝ) ^ (Real.sqrt (Real.log n) / (4 * (h+2:ℝ))) ≤ t := by
  have hb := log_square_bound hn hu
  push_cast at hb
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ (2:ℝ) ^ (k:ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      push_cast
      linarith
    _ ≤ (t:ℝ)^2 := by rw [Real.rpow_natCast]; exact_mod_cast hl

/-- The classical subpolynomial Erdős–Hajnal theorem. Natural logarithms,
unit prefactor, and an explicit positive constant depending only on the order of H. -/
theorem erdos_hajnal_classical [Fintype U] (H : SimpleGraph U) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 0 < n → ∀ G : SimpleGraph (Fin n), InducedFree H G →
      ∃ s : Finset (Fin n), Homogeneous G s ∧
        (2:ℝ) ^ (c * Real.sqrt (Real.log n)) ≤ s.card := by
  refine ⟨1 / (4 * (Fintype.card U+2:ℝ)),by positivity,?_⟩
  intro n hn G hf
  obtain ⟨k,hu,hl⟩ := eh_scale hf (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at hu
  obtain ⟨s,hs,hc⟩ := homNum_attained G
  refine ⟨s,hs,?_⟩
  rw [hc,div_mul_eq_mul_div,one_mul]
  exact power_from_square_scale hn hu hl

end Ehb
