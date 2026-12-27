module
public import EffectiveModularCurvesAndIsogenies.HodgeDeterminants

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
open Real

def isogenyExponent (g : ℕ) := 2^10 * g^3
def isogenyConstant (g : ℕ) := ((14*g)^(64*g^2))^(isogenyExponent g)

/-- Convert the explicit estimate to the single-height-factor format. -/
theorem explicit_degree_estimate (g d : ℕ) (hd : 0 < d) (h : ℝ) :
    ((14*(g:ℝ))^(64*g^2) * d * max (max 1 h) (log d)^2)^(isogenyExponent g)
      ≤ (isogenyConstant g : ℝ) * (max 1 h * d)^(3*isogenyExponent g) := by
  have hp : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hm : 1 ≤ max (1:ℝ) h := le_max_left _ _
  have hx : (0:ℝ) < max 1 h := by linarith
  have hd' : (d:ℝ) ≤ max 1 h * d := le_mul_of_one_le_left (by positivity) hm
  have hle : max (max 1 h) (log d) ≤ max 1 h * d := max_le
    (le_mul_of_one_le_right hx.le hp) ((log_le_self (by positivity)).trans hd')
  have hlarge : 0 ≤ max (max 1 h) (log d) := hx.le.trans (le_max_left _ _)
  unfold isogenyConstant
  push_cast
  rw [pow_mul _ 3 (isogenyExponent g), ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (14*(g:ℝ))^(64*g^2) * (max 1 h * d) * (max 1 h * d)^2 := by
      gcongr
    _ = _ := by ring

theorem explicit_isogeny_input {A : Type*} (rel : A → A → Prop)
    (deg : A → A → ℕ → Prop) (height : A → ℝ) (g d : ℕ) (hd : 0 < d)
    (estimate : ∀ a b, rel a b → ∃ n : ℕ, 0 < n ∧ deg a b n ∧
      (n : ℝ) ≤ ((14*(g:ℝ))^(64*g^2) * d * max (max 1 (height a)) (log d)^2)^(isogenyExponent g)) :
    MasserWustholz rel deg height d (isogenyConstant g) (3*isogenyExponent g) := by
  constructor
  intro a b h
  obtain ⟨n,hn,hdeg,he⟩ := estimate a b h
  exact ⟨n,hn,hdeg,he.trans (explicit_degree_estimate _ _ hd _)⟩

theorem polynomial_class_bound (g b : ℕ) : classBound g b ≤ b^(4*g^2+1) := by
  unfold classBound
  calc
    _ ≤ ∑ _ ∈ Finset.range b, b^((2*g)*(2*g)) := by
      refine Finset.sum_le_sum fun i hi => Nat.pow_le_pow_left ?_ _
      exact Finset.mem_range.mp hi
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, pow_succ,
        show 2*g*(2*g) = 4*g^2 by ring, mul_comm]

theorem small_kernel_pool : classBound 1 5 = 979 := by decide +kernel

#print axioms explicit_degree_estimate
#print axioms explicit_isogeny_input
#print axioms polynomial_class_bound
#print axioms small_kernel_pool
end EffectiveModularCurvesAndIsogenies
