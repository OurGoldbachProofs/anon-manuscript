import AllGenusPrimeTwist.AdmissibilityAndParity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! The analytic hypothesis is an absolute error estimate for cumulative counts
at the two endpoints. The interval bound and the cost in the number of places follow. -/
noncomputable section
namespace AllGenusPrimeTwist.Window
open AllGenusPrimeTwist.Local
open Real Finset
variable {m : ℕ}
def degree (m : ℕ) : ℝ := 4 * (2:ℝ)^m

def height (N X : ℕ) : ℝ := log (2 * N * (X : ℝ))

def primes (N : ℕ) (p : Fin m → ℕ) (a : Tag m) (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter (inClass N p a)

def interval (N : ℕ) (p : Fin m → ℕ) (a : Tag m) (X : ℕ) :=
  primes N p a (2*X) \ primes N p a X

theorem member (N : ℕ) (p : Fin m → ℕ) (a : Tag m) (X q : ℕ) :
    q ∈ interval N p a X ↔ X < q ∧ q ≤ 2*X ∧ inClass N p a q := by
  classical
  simp only [interval,primes,mem_sdiff,mem_filter,mem_range,Nat.lt_succ_iff]
  grind

/-- A normalized consequence of the unramified version of Corollary 1.2
of Grenié and Molteni. The function I can be the logarithmic integral. -/
def Chebotarev (N : ℕ) (p : Fin m → ℕ) (X : ℕ) : Prop :=
  ∃ I : ℕ → ℝ, (X : ℝ) ≤ (I (2*X) - I X) * log (2*X : ℝ) ∧
    ∀ a : Tag m, ∀ t : ℕ, t = X ∨ t = 2*X →
      |((primes N p a t).card : ℝ) - I t / degree m| ≤ √(t:ℝ) * height N X

theorem threshold (X L : ℝ) (hx : 0 ≤ X)
    (h : 576 * (4:ℝ)^m * L^4 ≤ X) : 6 * degree m * L^2 ≤ √X := by
  have hs : (6 * degree m * L^2)^2 ≤ X := by
    rw [degree,mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2, pow_mul]
    convert h using 1
    ring
  nlinarith only [hs, Real.sq_sqrt hx, Real.sqrt_nonneg X]

theorem estimate (N : ℕ) (p : Fin m → ℕ) (X : ℕ) (hn : 1 ≤ N) (hx : 2 ≤ X)
    (hc : 576 * (4:ℝ)^m * height N X ^ 4 ≤ (X:ℝ))
    (ha : Chebotarev N p X) (a : Tag m) :
    (X:ℝ) / (8 * 2^m * log (2*X : ℝ)) ≤ (interval N p a X).card := by
  classical
  obtain ⟨I,hI,hb⟩ := ha
  have x : (2:ℝ) ≤ X := by exact_mod_cast hx
  have n : (1:ℝ) ≤ N := by exact_mod_cast hn
  have lg : 0 < log (2*X : ℝ) := Real.log_pos (by linarith)
  have le : log (2*X : ℝ) ≤ height N X := by
    apply Real.log_le_log (by linarith)
    nlinarith
  have H : 0 < height N X := lg.trans_le le
  have hp : 0 < degree m := by unfold degree; positivity
  have r : √((↑(2 * X : ℕ)) : ℝ) ≤ 2 * √(X:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    push_cast
    rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ X)]
    linarith
  have ht := threshold (X:ℝ) (height N X) (m := m) (by positivity) hc
  have err : (3 * √(X:ℝ) * height N X) * (2 * degree m * log (2*X:ℝ)) ≤ X := by
    calc
      _ ≤ (3 * √(X:ℝ) * height N X) * (2 * degree m * height N X) := by gcongr
      _ = √(X:ℝ) * (6 * degree m * height N X ^ 2) := by ring
      _ ≤ √(X:ℝ) * √(X:ℝ) := by gcongr
      _ = _ := Real.mul_self_sqrt (by positivity)
  have Hx := (abs_le.mp (hb a X (.inl rfl))).2
  have Hy := (abs_le.mp (hb a (2*X) (.inr rfl))).1
  have sub : primes N p a X ⊆ primes N p a (2*X) := by
    intro q
    simp only [primes,mem_filter,mem_range]
    exact fun h => ⟨by have := h.1; omega,h.2⟩
  have delta : (I (2*X)-I X) / degree m ≤
      (interval N p a X).card + 3 * √(X:ℝ) * height N X := by
    rw [interval, card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub),sub_div]
    linarith only [Hx, Hy, mul_le_mul_of_nonneg_right r H.le]
  rw [show (8:ℝ) * 2^m = 2 * degree m by rw [degree]; ring]
  apply (div_le_iff₀ (by positivity)).mpr
  have hd := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp delta) lg.le
  linarith only [hI,hd,err]

end AllGenusPrimeTwist.Window
