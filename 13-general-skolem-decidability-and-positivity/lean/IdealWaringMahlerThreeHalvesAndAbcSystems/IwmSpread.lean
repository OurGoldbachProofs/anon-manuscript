module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmShadow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem no_narrow_tail {p q N : ℕ} {x t : ℝ} (hq : 1 < q) (hp : q < p)
    (hc : p.Coprime q) (hx : 0 < x) (ht : t < 1/(p:ℝ))
    (hs : ∀ i j, N ≤ i → N ≤ j → |frac p q x j - frac p q x i| < t) : False := by
  have hq' : 0 < q := by omega
  have hp' : 0 < p := by omega
  have hh := (lt_div_iff₀ (by positivity)).mp ht
  let δ := (1-p*t)/(q:ℝ)
  have hd : 0 < δ := div_pos (by linarith) (by positivity)
  obtain ⟨B,hB⟩ := exists_nat_gt (1/δ)
  have hb : 0 < B := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 1/δ) hB)
  obtain ⟨L,hL⟩ := floor_gap hq' hp hx
  let m := max N L
  have hm : p*t + q*δ ≤ 1 := by
    unfold δ
    rw [mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
    linarith
  exact block_obstruction (N := m) hq' hp hc hx hm
    (fun i j hi hj => hs i j ((le_max_left _ _).trans hi) ((le_max_left _ _).trans hj))
    (fun i j hi => hL i j ((le_max_right _ _).trans hi)) hb
    ((div_lt_iff₀ hd).mp hB).le (Nat.lt_pow_self hq)

theorem no_narrow_interval {p q : ℕ} {x a b : ℝ} (hq : 1 < q) (hp : q < p)
    (hc : p.Coprime q) (hx : 0 < x) (ht : b-a < 1/(p:ℝ))
    (hs : ∀ᶠ n in Filter.atTop, a < frac p q x n ∧ frac p q x n < b) : False := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hs
  apply no_narrow_tail (N := N) hq hp hc hx ht
  intro i j hi hj
  rw [abs_lt]
  constructor <;> linarith [hN i hi, hN j hj]

end Iwm
