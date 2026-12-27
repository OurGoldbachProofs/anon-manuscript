import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherGenusFrobenius.PrimeEstimates

/-- Analytic interface for the completed function including removed polar factors. -/
def CompletedRH (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ F 0 ≠ 0 ∧ F 1 ≠ 0 ∧ ∀ z, F z = 0 → z.re = 1/2

def ArtinInput {ι : Type} (completed : ι → ℂ → ℂ) : Prop :=
  ∀ ρ, CompletedRH (completed ρ)

def SymmetricInput (completed : ℕ → ℂ → ℂ) : Prop :=
  ∀ m : ℕ, 0 < m → CompletedRH (completed m)

def DedekindInput {K : Type} (completed : K → ℂ → ℂ) : Prop :=
  ∀ k, CompletedRH (completed k)

/-- A fixed character, with X and the derivative scale varying. -/
def VaryingTest {T : Type} (value : ℝ → T → ℂ) (norm : ℝ → ℝ → ℕ → T → ℝ)
    (α Z : ℝ) (l : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ a : ℝ, 0 ≤ a →
    ∀ ψ, ‖value X ψ‖ ≤ C * X^(α-1/2+(Z+1)*a/2+ε) * norm X a l ψ

theorem freeze_window {T : Type} (value : ℝ → T → ℂ) (norm : ℝ → ℝ → ℕ → T → ℝ)
    (α Z : ℝ) (l : ℕ) (h : VaryingTest value norm α Z l) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ ψ,
        ‖value X ψ‖ ≤ C * X^(α-1/2+ε) * norm X 0 l ψ := by
  obtain ⟨C,hc,hb⟩ := h ε he
  exact ⟨C,hc,fun X hx ψ => by simpa using hb X hx 0 le_rfl ψ⟩

def PatternInput (admissible : ℕ → ℝ → ℝ → ℕ → Prop)
    (good : ℝ → ℝ → ℕ → ℕ → Prop) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ δ τ : ℝ, 0 < δ → δ < 1/2 → 0 < τ → τ < 1 →
    ∃ β X₀ : ℝ, 0 < β ∧ ∀ X : ℝ, X₀ ≤ X → ∀ h : ℕ, admissible m β X h →
      (h:ℝ) ≤ X^((1:ℝ)/2-δ) → ∀ i : ℕ, i < h → good τ X h i

def PrimeIdealInput (ψ : ℕ → ℝ) (n D : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
    |ψ x - x| ≤ C * Real.sqrt x * Real.log x * (Real.log D + n * Real.log x)

def ConductedError {ι : Type} (e : ι → ℝ) (d Q : ι → ℝ) (X : ℝ) : Prop :=
  ∀ i, |e i| ≤ Real.sqrt X * (Real.log (Q i) + d i)

theorem conductor_transfer {ι : Type} (e : ι → ℝ) (d Q : ι → ℝ) (X B : ℝ)
    (h : ConductedError e d Q X) (cap : ∀ i, Real.log (Q i) ≤ d i * B) (i : ι) :
    |e i| ≤ d i * (Real.sqrt X * (B + 1)) := by
  refine (h i).trans ?_
  calc
    _ ≤ Real.sqrt X * (d i * B + d i) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (cap i) _) (Real.sqrt_nonneg X)
    _ = _ := by ring

theorem order_of_derivatives (n : ℕ) :
    n+1 ≤ 2*((n+2)/2) ∧ 2*((n+2)/2) ≤ n+2 := by omega

theorem sharp_parameter (z : ℝ) :
    z+2-min (z/2) 1 = max (2+z/2) (1+z) := by
  rcases le_total (z/2) 1 with h|h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_right (by linarith)]
    ring

theorem tensor_rank_saving (z small : ℝ) (hs : 2 ≤ small)
    (hle : small ≤ z) : 1/(z+1) ≤ 1/(small+1) ∧
    small+2-min (small/2) 1 = 1+small := by
  constructor
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · rw [min_eq_right (by linarith)]
    ring

theorem fixed_is_weaker :
    (∀ n : ℕ, ∃ c : ℕ, n ≤ c) ∧ ¬ ∃ c : ℕ, ∀ n : ℕ, n ≤ c := by
  exact ⟨fun n => ⟨n,le_rfl⟩, fun ⟨c,h⟩ => by have := h (c+1); omega⟩

theorem tail_sandwich (all kept removed target err : ℝ)
    (low : kept - removed ≤ all) (high : all ≤ kept)
    (h : |kept - target| ≤ err) :
    |all - target| ≤ err + removed := by
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1,h.2,high,low]

theorem square_log_budget (x y L : ℝ) (hx : 0 < x) (hy : 0 < y)
    (h : x ≤ y*L) : Real.log x ≤ Real.log y + Real.log L := by
  have hL : 0 < L := pos_of_mul_pos_right (hx.trans_le h) hy.le
  rw [← Real.log_mul hy.ne' hL.ne']
  exact Real.log_le_log hx h

end HigherGenusFrobenius.PrimeEstimates
