module
public import Layers

@[expose] public section
namespace ShortArcSpectral

/-- Positive Cauchy bound with mass from only one leg. -/
theorem paired_cells {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {U V : ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, y i ≤ V)
    (hv : 0 ≤ V) (mass : ∑ i ∈ s, x i ≤ U) :
    ∑ i ∈ s, x i*y i ≤ U*V :=
  (kernel_mass s x y hx rfl hy).trans (mul_le_mul_of_nonneg_right mass hv)

theorem step_lift {h v z : ℝ} (hh : 0 ≤ h) (hv : v+h ≤ 1)
    (hz : z ≤ h/2) : v+z ≤ 1 ∧ v+z-1 ≤ -(h/2) := by
  constructor <;> linarith

/-- After summing height shells, the noncentral rational centers cost
at most X*w. Here v and b are log_X of the step and the width. -/
theorem tails {v b : ℝ} (hw : v-1 ≤ b) (hb : b ≤ 0) :
    max v (v+b) ≤ 1+b ∧ 1+b ≤ 1 := by
  exact ⟨max_le (by linarith) (by linarith),by linarith⟩

theorem power_window {γ z : ℝ} (lo : 2*z < γ) (hi : 3*z < 1) :
    z < min γ (1-z)/2 ∧ 2*z < min γ (1-z) := by
  have q : 2*z < min γ (1-z) := lt_min lo (by linarith)
  exact ⟨by linarith, q⟩

theorem exceptional_fraction {η z : ℝ} (h : 2*z < η) :
    max (z+η/2) (2*z) < η := max_lt (by linarith) h

/-- Quantitative margins for a further union over shrinking subintervals. -/
theorem refine_cover {t a z γ : ℝ} (h : a+z < γ) (ha : t < a) (hz : 0 < z) :
    t < γ ∧ a < γ ∧ a+z < γ := by exact ⟨by linarith,by linarith,h⟩

/-- Push-pull by an odd-degree cover gives an injective map on
elements annihilated by two. -/
theorem odd_injection {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (pull : A → B) (norm : B → A) (n : ℕ)
    (relation : ∀ x : A, norm (pull x) = (n*2+1) • x)
    {x y : A} (hx : (2:ℕ) • x = 0) (hy : (2:ℕ) • y = 0) (h : pull x = pull y) :
    x = y := by
  have q := congrArg norm h
  rw [relation, relation, Nat.mul_comm n 2, add_nsmul, add_nsmul, mul_nsmul, mul_nsmul, hx, hy,
    nsmul_zero, one_nsmul, one_nsmul, zero_add, zero_add] at q
  exact q

#print axioms paired_cells
#print axioms step_lift
#print axioms tails
#print axioms power_window
#print axioms exceptional_fraction
#print axioms refine_cover
#print axioms odd_injection
end ShortArcSpectral
