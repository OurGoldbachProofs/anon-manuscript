module
public import Mathlib.Algebra.Order.Ring.Pow
public import LorentzianMatroidExpansion.WalkDiameter
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion.Walk

theorem halve {c : ℝ} (hc : -1 ≤ c) (hl : c < 1) :
    ((1+c)/2)^(2 * ⌈1/(1-c)⌉₊) * 2 ≤ 1 := by
  let m := ⌈1/(1-c)⌉₊
  let a := (1-c)/2
  have h : 1 ≤ (m : ℝ) * (1-c) :=
    (div_le_iff₀ (sub_pos.mpr hl)).mp (Nat.le_ceil _)
  have hi := one_add_mul_le_pow (show -2 ≤ a by unfold a; linarith) (2*m)
  push_cast at hi
  have h2 : (2 : ℝ) ≤ (1+a)^(2*m) := by unfold a at *; linarith
  have ha : 0 ≤ (1+c)/2 := by linarith
  have hb : 0 ≤ 1+a := by unfold a; linarith
  have hp : (1+c)/2 * (1+a) ≤ 1 := by
    unfold a
    linarith only [sq_nonneg (1-c)]
  apply (mul_le_mul_of_nonneg_left h2 (pow_nonneg ha (2*m))).trans
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg ha hb) hp

def diameterBound (c total minimum : ℝ) :=
  ⌈1/(1-c)⌉₊ * (Nat.log 2 ⌈total^2 / minimum^2⌉₊ + 1)

theorem Graph.log_diameter {α : Type*} [Fintype α] [DecidableEq α] (G : Graph α)
    {c : ℝ} (hs : G.Spectral c) (hc : -1 ≤ c) (hl : c < 1)
    {m : ℝ} (hm : 0 < m) (hd : ∀ x, m ≤ G.deg x) (x y : α) :
    G.Reach (diameterBound c G.mass m) x y := by
  apply G.diameter hs hc _ hm hd
  let b := ⌈G.mass^2 / m^2⌉₊
  let k := Nat.log 2 b + 1
  have hk : (b : ℝ) < (2:ℝ)^k := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
  have hratio : G.mass^2 < 2^k * m^2 :=
    (div_lt_iff₀ (sq_pos_of_pos hm)).mp ((Nat.le_ceil _).trans_lt hk)
  have hp : ((1+c)/2)^(2 * diameterBound c G.mass m) * 2^k ≤ 1 := by
    unfold diameterBound
    rw [← Nat.mul_assoc, pow_mul, ← mul_pow]
    exact pow_le_one₀ (mul_nonneg (pow_nonneg (by linarith) _) (by norm_num)) (halve hc hl)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2:ℝ)^k by positivity)
  have h := mul_le_mul_of_nonneg_right hp (sq_nonneg G.mass)
  linarith only [h, hratio]

end LorentzianMatroidExpansion.Walk
