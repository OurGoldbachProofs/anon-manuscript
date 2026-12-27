module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmPillaiHeight
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

noncomputable def expLimit (a : ℕ) (H : ℝ) := ⌊Real.log H / Real.log a⌋₊

theorem exp_limit {a x : ℕ} {H : ℝ} (ha : 1 < a) (h : (a:ℝ)^x ≤ H) :
    x ≤ expLimit a H := by
  have hp : 1 < (a:ℝ) := by exact_mod_cast ha
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hl
  exact Nat.le_floor ((le_div_iff₀ (Real.log_pos hp)).mpr hl)

theorem pillai_max {a b x y c : ℕ} {M e : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 0 < c) (eq : Nat.dist (a^x) (b^y) = c)
    (hm : 0 ≤ M) (he : 0 < e) (abc : EffectiveAbcMax M e) :
    let H := max (M*c) (((c:ℝ)*(a*b))^(1+e))
    x ≤ expLimit a H ∧ y ≤ expLimit b H := by
  have h := pillai_height (K := 1) (by omega : 0 < a) (by omega : 0 < b) hc eq hm
    zero_le_one he (by
      intro A B C ht
      rw [one_mul]
      exact abc A B C ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1)
  rw [one_mul,max_le_iff] at h
  exact ⟨exp_limit ha h.1,exp_limit hb h.2⟩

theorem pillai_multiplier {a b x y c : ℕ} {K e : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 0 < c) (eq : Nat.dist (a^x) (b^y) = c)
    (hk : 0 ≤ K) (he : 0 < e) (abc : EffectiveAbc K e) :
    let H := K*((c:ℝ)*(a*b))^(1+e)
    x ≤ expLimit a H ∧ y ≤ expLimit b H := by
  have h := pillai_height (M := 0) (by omega : 0 < a) (by omega : 0 < b) hc eq le_rfl
    hk he (by
      intro A B C ht
      exact le_max_of_le_right (abc A B C ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1))
  rw [zero_mul,max_eq_right (by positivity : (0:ℝ) ≤ K*((c:ℝ)*(a*b))^(1+e)),max_le_iff] at h
  exact ⟨exp_limit ha h.1,exp_limit hb h.2⟩

end Iwm
