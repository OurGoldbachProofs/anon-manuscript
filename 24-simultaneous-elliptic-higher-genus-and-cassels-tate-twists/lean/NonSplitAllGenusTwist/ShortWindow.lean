import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonSplitAllGenusTwist.Window
open Real Finset
noncomputable section

def height (N X : ℕ) := log (2 * (N:ℝ) * X)

def primes (N : ℕ) (C : ℕ → Prop) (x : ℕ) := by
  classical
  exact (range (x+1)).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ C q)

def interval (N : ℕ) (C : ℕ → Prop) (X : ℕ) :=
  primes N C (2*X) \ primes N C X

theorem member (N : ℕ) (C : ℕ → Prop) (X q : ℕ) :
    q ∈ interval N C X ↔ X < q ∧ q ≤ 2*X ∧ q.Prime ∧ ¬ q ∣ N ∧ C q := by
  classical
  simp only [interval,primes,mem_sdiff,mem_filter,mem_range,Nat.lt_succ_iff]
  grind

def theta (N : ℕ) (C : ℕ → Prop) (x : ℕ) := ∑ q ∈ primes N C x, log (q : ℝ)

/-- Normalized endpoint estimate after deleting prime powers and exclusions. -/
def Endpoints (N n X : ℕ) (δ : ℝ) (C : ℕ → Prop) :=
  ∀ t : ℕ, t = X ∨ t = 2*X →
    |theta N C t / δ - (t:ℝ)| ≤ 100 * n * √(X:ℝ) * height N X ^ 2

theorem budget (X n L : ℝ) (hx : 0 ≤ X)
    (h : (1000*n)^2 * L^4 ≤ X) : 100*n*√X*L^2 ≤ X/10 := by
  have hs : (1000*n*L^2)^2 ≤ X := by convert h using 1; ring
  have ht : 1000*n*L^2 ≤ √X := by
    nlinarith only [hs,sq_sqrt hx,sqrt_nonneg X]
  have hm := mul_le_mul_of_nonneg_left ht (sqrt_nonneg X)
  nlinarith only [hm,mul_self_sqrt hx]

theorem lower (N n X : ℕ) (δ : ℝ) (C : ℕ → Prop) (hx : 2 ≤ X) (hd : 0 < δ)
    (large : (1000*(n:ℝ))^2 * height N X ^ 4 ≤ (X:ℝ)) (h : Endpoints N n X δ C) :
    δ * X / (2 * log (2*X:ℝ)) ≤ (interval N C X).card := by
  classical
  have xx : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hl : 0 < log (2*X:ℝ) := log_pos (by linarith)
  have h₁ := (abs_le.mp (h X (.inl rfl))).2
  have h₂ := (abs_le.mp (h (2*X) (.inr rfl))).1
  push_cast at h₂
  have e := budget X n (height N X) (by positivity) large
  have hi : (X:ℝ)/2 ≤ (theta N C (2*X) - theta N C X)/δ := by
    rw [sub_div]
    linarith only [h₁,h₂,e,xx]
  have sub : primes N C X ⊆ primes N C (2*X) := by
    intro q
    simp only [primes,mem_filter,mem_range]
    exact fun z => ⟨by have := z.1; omega,z.2⟩
  have diff : ∑ q ∈ interval N C X, log (q:ℝ) = theta N C (2*X) - theta N C X := by
    rw [interval,theta,theta,eq_sub_iff_add_eq, sum_sdiff sub]
  have up : theta N C (2*X) - theta N C X ≤
      (interval N C X).card * log (2*X:ℝ) := by
    rw [← diff,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro q hq
    obtain ⟨_,hqx,hp,_⟩ := (member _ _ _ _).mp hq
    apply log_le_log (by exact_mod_cast hp.pos)
    exact_mod_cast hqx
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [(le_div_iff₀ hd).mp hi,up]

theorem witness (N n X : ℕ) (δ : ℝ) (C : ℕ → Prop) (hx : 2 ≤ X) (hd : 0 < δ)
    (large : (1000*(n:ℝ))^2 * height N X ^ 4 ≤ (X:ℝ)) (h : Endpoints N n X δ C) :
    ∃ q ∈ interval N C X, C q := by
  have xx : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hl : 0 < log (2*X:ℝ) := log_pos (by linarith)
  have hc : (0:ℝ) < (interval N C X).card :=
    lt_of_lt_of_le (by positivity) (lower N n X δ C hx hd large h)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (interval N C X).card by exact_mod_cast hc)
  exact ⟨q,hq,((member _ _ _ _).mp hq).2.2.2.2⟩

end
end NonSplitAllGenusTwist.Window
