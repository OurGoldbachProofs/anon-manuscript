import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveUnlikelyIntersections.ArithmeticHypotheses

/- These predicates use a fixed presentation of the variety, model, heights
   and local tests. Points and fields range over the chosen presentation. -/
variable {P F : Type*}

def TruncatedVojta (degree : P → ℕ) (disc contacts logCanonical big : P → ℝ)
    (boundary : Set P) (properClosed : Set P → Prop) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ ε : ℚ, 0 < ε → ∃ Z : Set P, properClosed Z ∧ boundary ⊆ Z ∧
    ∃ C : ℕ, 0 < C ∧ ∀ x, x ∉ Z → degree x ≤ r →
      logCanonical x ≤ disc x + contacts x + ε * big x + C

def DedekindERH (zeta : F → ℂ → ℂ) : Prop :=
  ∀ K (s : ℂ), 0 < s.re → s.re < 1 → zeta K s = 0 → s.re = 1/2

def EulerFactorization (zeta : F → ℂ → ℂ) (extension base : F) (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → zeta extension s = zeta base s * L s

def PilaWilkieCount (size : P → ℝ) (transcendental : Set P)
    (rational : Set P) (ε C : ℝ) : Prop :=
  ∀ X : Finset P, ∀ H : ℝ, 1 ≤ H →
    (∀ x ∈ X, x ∈ transcendental ∩ rational ∧ size x ≤ H) →
    (X.card : ℝ) ≤ C * H^ε

def PowerOrbit (complexity : P → ℕ) (orbit : P → Finset P) (A k : ℕ) : Prop :=
  ∀ p, complexity p ≤ A * (orbit p).card^k

theorem quadratic_zero_free {zeta : F → ℂ → ℂ} {K k : F} {L : ℂ → ℂ}
    (erh : DedekindERH zeta) (fac : EulerFactorization zeta K k L)
    {s : ℂ} (lo : 1/2 < s.re) (hi : s.re < 1) : L s ≠ 0 := by
  intro hz
  have pos : 0 < s.re := by linarith
  have h := fac s pos hi
  rw [hz, mul_zero] at h
  exact (ne_of_gt lo) (erh K s pos hi h)

theorem absorb_contacts {degree : P → ℕ} {disc contacts logCanonical big : P → ℝ}
    {boundary : Set P} {properClosed : Set P → Prop}
    (input : TruncatedVojta degree disc contacts logCanonical big boundary properClosed)
    {r : ℕ} (hr : 0 < r) {ε : ℚ} (he : 0 < ε)
    {B a : ℝ} (gap : (ε : ℝ) < a) :
    ∃ Z : Set P, properClosed Z ∧ boundary ⊆ Z ∧ ∃ C : ℕ,
      ∀ x, x ∉ Z → degree x ≤ r →
        a * big x + contacts x ≤ logCanonical x + B →
        big x ≤ (disc x + C + B) / (a - ε) := by
  obtain ⟨Z, hz, hb, C, _, h⟩ := input r hr ε he
  refine ⟨Z, hz, hb, C, ?_⟩
  intro x hx hd hlow
  apply (le_div_iff₀ (sub_pos.mpr gap)).mpr
  linarith only [h x hx hd, hlow]

theorem combine_count {size : P → ℝ} {T R : Set P} {ε C H : ℝ}
    (count : PilaWilkieCount size T R ε C) (hH : 1 ≤ H)
    {c : P → ℕ} {O : P → Finset P} {A k : ℕ} (growth : PowerOrbit c O A k)
    (p : P) (eligible : ∀ x ∈ O p, x ∈ T ∩ R ∧ size x ≤ H) :
    (c p : ℝ) ≤ A * (C * H^ε)^k := by
  have h := count (O p) H hH eligible
  have h₀ : (c p : ℝ) ≤ A * ((O p).card : ℝ)^k := by exact_mod_cast growth p
  exact h₀.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h k)
    (by positivity))

theorem bounded_stages_unbounded_union :
    (∀ n : ℕ, {i : ℕ | i ≤ n}.Finite) ∧
    (∀ n : ℕ, ∃ i : ℕ, (∃ m : ℕ, i ≤ m) ∧ n < i) :=
  ⟨fun n => Set.finite_Iic n, fun n => ⟨n+1, ⟨_, le_rfl⟩, n.lt_succ_self⟩⟩

end EffectiveUnlikelyIntersections.ArithmeticHypotheses

#print axioms EffectiveUnlikelyIntersections.ArithmeticHypotheses.quadratic_zero_free
#print axioms EffectiveUnlikelyIntersections.ArithmeticHypotheses.absorb_contacts
#print axioms EffectiveUnlikelyIntersections.ArithmeticHypotheses.combine_count
#print axioms EffectiveUnlikelyIntersections.ArithmeticHypotheses.bounded_stages_unbounded_union
