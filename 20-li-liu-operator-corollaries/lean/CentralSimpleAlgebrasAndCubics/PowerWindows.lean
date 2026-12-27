import CentralSimpleAlgebrasAndCubics.Family

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Window

def threshold (k d M : ℕ) : ℕ := 2 + 2*d*384*(M+8)^2 + d*k*10

theorem power_windows {k d M n : ℕ} (hm : 0 < M) (hn : threshold k d M ≤ n) :
    Room k d M (n^8) (n^7) := by
  unfold threshold at hn
  have h : 2 ≤ n := by omega
  have h1 : 1 ≤ n := by omega
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast h1
  have h6 : (n:ℝ) ≤ (n:ℝ)^6 := le_self_pow₀ hn' (by decide)
  have h7 : n^7 ≤ n^8 := pow_le_pow_right₀ h1 (by decide)
  refine ⟨h.trans (le_self_pow₀ h1 (by decide)),h7,?_⟩
  have pos : (0:ℝ) < n := by linarith
  have mpos : (0:ℝ) < M := by exact_mod_cast hm
  have hl : Real.log ((M:ℝ)*n^8) ≤ (M+8)*(n:ℝ) := by
    rw [Real.log_mul mpos.ne' (by positivity),Real.log_pow]
    norm_num
    nlinarith [Real.log_le_sub_one_of_pos pos,Real.log_le_sub_one_of_pos mpos]
  have hll : Real.log ((M:ℝ)*n^8)^2 ≤ ((M+8)*(n:ℝ))^2 := by
    apply pow_le_pow_left₀ (Real.log_nonneg _) hl
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (one_le_pow₀ hn')
  have hu : Real.log ((n:ℝ)^8+n^7) ≤ 10*(n:ℝ)^6 := by
    have e : (n:ℝ)^7 ≤ n^8 := by exact_mod_cast h7
    apply (Real.log_le_log (by positivity) (show (n:ℝ)^8+n^7 ≤ 2*n^8 by linarith)).trans
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos pos,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  unfold error
  push_cast
  rw [show Real.sqrt ((n:ℝ)^8)=(n:ℝ)^4 by
    rw [show (n:ℝ)^8=((n:ℝ)^4)^2 by ring,Real.sqrt_sq (by positivity)]]
  have hc : 2*(d:ℝ)*384*(M+8)^2+d*k*10 ≤ n := by
    exact_mod_cast (show 2*d*384*(M+8)^2+d*k*10 ≤ n by omega)
  calc
    _ ≤ 2*(d:ℝ)*(384*n^4*((M+8)*n)^2)+d*k*(10*n^6) := by gcongr
    _ = (2*(d:ℝ)*384*(M+8)^2+d*k*10)*n^6 := by ring
    _ ≤ (n:ℝ)*n^6 := by gcongr
    _ = _ := by ring

end Window

namespace Cubic
open Window

theorem product_pos {L : List ℕ} (h : Places L) : 0 < L.prod :=
  List.prod_pos (fun q hq => (h q hq).1.pos)

theorem infinite_products {k N : ℕ} (hk : ¬ 3 ∣ k)
    (erh : ∀ n ≥ N, CubicERH (n^8) (n^7)) :
    Set.Infinite {M : ℕ | ∃ L : List ℕ, L.prod = M ∧ L.length = k ∧ L.Nodup ∧ Places L ∧
      Family ℝ L ∧ (∀ p : ℕ, ∀ [Fact p.Prime], Family ℚ_[p] L) ∧ ¬Family ℚ L} := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B,hB⟩
  let n := B + N + threshold k 18 6 + 1
  have ht : threshold k 18 6 ≤ n := by unfold n; omega
  obtain ⟨L,hn,hl,hq,h,_⟩ := short_window (power_windows (by decide) ht) (erh n (by unfold n; omega))
  have hb : L.prod ≤ B := hB (show L.prod ∈ _ from
    ⟨L,rfl,hl,hn,h,family_wall h hn (by rwa [hl])⟩)
  obtain ⟨q,hmem⟩ := List.exists_mem_of_length_pos (l := L) (by omega)
  have hle := Nat.le_of_dvd (product_pos h) (List.dvd_prod hmem)
  have he : n ≤ n^8 := le_self_pow₀ (by unfold n; omega) (by decide)
  have hgt := (hq q hmem).1
  have : B < n := by unfold n; omega
  omega

end Cubic
end CentralSimpleAlgebrasAndCubics
