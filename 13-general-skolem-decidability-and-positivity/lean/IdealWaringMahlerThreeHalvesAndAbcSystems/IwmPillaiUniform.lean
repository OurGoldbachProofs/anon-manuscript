module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmPillaiBases
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmPillaiExponents

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem uniform_pillai {a b x y c : ℕ} {K M : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hx : 2 ≤ x) (hy : 2 ≤ y) (hc : 0 < c)
    (eq : Nat.dist (a^x) (b^y) = c) (hm : 0 ≤ M) (hk : 0 ≤ K)
    (abc : ∀ A B C, Triple A B C → (C:ℝ) ≤ max M (K*(rad (A*B*C):ℝ)^(1+1/6:ℝ))) :
    max ((a:ℝ)^x) ((b:ℝ)^y) ≤ max ((c:ℝ)^2) (max (M*c) (K^36*(c:ℝ)^42)) := by
  by_cases h : x = 2 ∧ y = 2
  · obtain ⟨rfl,rfl⟩ := h
    exact le_max_of_le_left (by exact_mod_cast square_difference hc eq)
  have pa : 1 ≤ (a:ℝ) := by exact_mod_cast ha.le
  have pb : 1 ≤ (b:ℝ) := by exact_mod_cast hb.le
  let H := max ((a:ℝ)^x) ((b:ℝ)^y)
  have h1 : (a:ℝ)^x ≤ H := le_max_left _ _
  have h2 : (b:ℝ)^y ≤ H := le_max_right _ _
  have h3 : (0:ℝ) < H := lt_of_lt_of_le (by positivity) h1
  have hl : ((a:ℝ)*b)^6 ≤ H^5 := by
    rcases le_or_gt 3 y with h4|h4
    · exact small_product (by positivity) (by positivity) ((pow_le_pow_right₀ pa hx).trans h1)
        ((pow_le_pow_right₀ pb h4).trans h2)
    rw [mul_comm]
    exact small_product (by positivity) (by positivity) ((pow_le_pow_right₀ pb hy).trans h2)
      ((pow_le_pow_right₀ pa (by omega)).trans h1)
  apply le_max_of_le_right
  rcases le_max_iff.mp (pillai_height (by omega) (by omega) hc eq hm hk
    (by norm_num : (0:ℝ) < 1/6) abc) with hh|hh
  · exact le_max_of_le_left hh
  exact le_max_of_le_right (pillai_absorb h3 hk (by positivity) (by positivity) hl hh)

theorem effective_pillai {a b x y c : ℕ} {M : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hx : 2 ≤ x) (hy : 2 ≤ y) (hc : 0 < c)
    (eq : Nat.dist (a^x) (b^y) = c) (hm : 0 ≤ M) (abc : EffectiveAbcMax M (1/6)) :
    max ((a:ℝ)^x) ((b:ℝ)^y) ≤ max ((c:ℝ)^2) (max (M*c) ((c:ℝ)^42)) := by
  have h := uniform_pillai ha hb hx hy hc eq hm (K := 1) zero_le_one (by
    intro A B C ht
    rw [one_mul]
    exact abc A B C ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1)
  simpa only [one_pow,one_mul] using h

end Iwm
