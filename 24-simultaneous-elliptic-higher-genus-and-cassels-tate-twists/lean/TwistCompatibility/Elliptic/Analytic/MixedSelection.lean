import TwistCompatibility.Elliptic.Analytic.ShortWindowGRH
import TwistCompatibility.Elliptic.Mixed.Joint

noncomputable section
namespace TwistCompatibility.Elliptic.Analytic
open Finset
open scoped Classical

open Mixed Module

/-- The first score is constant on a label. The parity and splitting type
belong to the second curve. -/
structure Targets where
  s₁ : ℕ
  r₁ : ℕ
  w : ℕ
  r₂ : ℕ
  split : Bool

variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {B₀ : Submodule F V}

def rate (z : Targets) (ρ : Dual F B₀) : ℚ :=
  (if z.s₁ = z.r₁ then 1 else 0) *
    proportion (finrank F V) (h B₀) z.w z.r₂ z.split (ρ ≠ 0)

def succeeds (z : Targets) (φ : Dual F V) : Prop :=
  z.s₁ = z.r₁ ∧ pass (finrank F V) z.w z.r₂ z.split (φ ≠ 0)

/-- Only a genuinely varying split fiber requires the additional sign sums. -/
def varying (z : Targets) (ρ : Dual F B₀) : Prop :=
  z.s₁ = z.r₁ ∧ z.w = z.r₂ ∧ z.split = true ∧
    finrank F V = z.r₂ + 1 ∧ ρ = 0 ∧ 0 < h B₀

omit [FiniteDimensional F V] in
theorem rate_half (z : Targets) (ρ : Dual F B₀) :
    rate z ρ = 0 ∨ 1/2 ≤ rate z ρ := by
  unfold rate
  split
  · rw [one_mul]
    exact positive_half _ _ _ _ _ _
  exact Or.inl (zero_mul _)

theorem no_variation {φ : Dual F V} (he : φ.domRestrict B₀ = 0) (hh : h B₀ = 0) :
    φ = 0 := by
  unfold h at hh
  have heq : B₀ = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm B₀.finrank_le (Nat.sub_eq_zero_iff_le.mp hh))
  apply LinearMap.ext
  intro x
  exact DFunLike.congr_fun he ⟨x, by rw [heq]; trivial⟩

/-- Pointwise classification. In the two constant cases the statement covers
every extension of the old signs, independently of its distribution. -/
theorem rate_cases (z : Targets) (ρ : Dual F B₀) :
    (rate z ρ = 0 ∧ ∀ φ : Dual F V, (z.split = true → φ.domRestrict B₀ = ρ) → ¬succeeds z φ) ∨
    (rate z ρ = 1 ∧ ∀ φ : Dual F V, (z.split = true → φ.domRestrict B₀ = ρ) → succeeds z φ) ∨
    (varying z ρ ∧ rate z ρ = 1 - (2 ^ h B₀ : ℚ)⁻¹ ∧ ∀ φ : Dual F V, succeeds z φ ↔ φ ≠ 0) := by
  by_cases h₁ : z.s₁ = z.r₁
  case neg => left; simp [rate, succeeds, h₁]
  by_cases hw : z.w = z.r₂
  case neg => left; simp [rate, proportion, succeeds, Mixed.pass, hw]
  by_cases hb : finrank F V ≤ z.r₂
  · right; left; simp [rate, proportion, succeeds, Mixed.pass, h₁, hw, hb]
  by_cases hs : z.split = true
  case neg =>
    have hi : z.split = false := by cases he : z.split <;> simp_all
    left
    simp [rate, proportion, succeeds, Mixed.pass, hi, h₁, hw, hb]
  by_cases ht : z.r₂ + 2 ≤ finrank F V
  · left
    have hn : finrank F V ≠ z.r₂ + 1 := by omega
    simp [rate, proportion, succeeds, Mixed.pass, hs, h₁, hw, ht, hb, hn]
  have hd : finrank F V = z.r₂ + 1 := by omega
  have hj (φ : Dual F V) : succeeds z φ ↔ φ ≠ 0 := by
    simp [succeeds, Mixed.pass, h₁, hw, hs, hd]
  by_cases hr : ρ = 0
  case neg =>
    right; left
    refine ⟨by simp [rate, proportion, h₁, hw, hs, hd, hr], ?_⟩
    intro φ he
    apply (hj φ).mpr
    rintro rfl
    exact hr (he hs).symm
  by_cases hh : h B₀ = 0
  · left
    refine ⟨by simp [rate, proportion, h₁, hw, hs, hd, hr, hh], ?_⟩
    exact fun φ he hp => (hj φ).mp hp (no_variation ((he hs).trans hr) hh)
  right; right
  exact ⟨⟨h₁, hw, hs, hd, hr, Nat.pos_of_ne_zero hh⟩,
    by simp [rate, proportion, h₁, hw, hs, hd, hr], hj⟩

theorem success_positive (z : Targets) {ρ : Dual F B₀} {φ : Dual F V}
    (hρ : z.split = true → φ.domRestrict B₀ = ρ) (hs : succeeds z φ) : 0 < rate z ρ := by
  rcases rate_cases z ρ with ⟨_, h₀⟩ | ⟨h₁, _⟩ | ⟨hv, he, _⟩
  · exact False.elim (h₀ φ hρ hs)
  · rw [h₁]; norm_num
  rw [he, sub_pos]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hv.2.2.2.2.2.ne')

variable {S : Finset ℕ} {X : ℝ}

def jointClass (hs : OddSupport S) (a : Label S) (z : Targets) (φ : ℕ → Dual F V) (q : ℕ) : Prop :=
  matchesClass hs a q ∧ succeeds z (φ q)

def consistent (hs : OddSupport S) (a : Label S) (z : Targets) (ρ : Dual F B₀)
    (φ : ℕ → Dual F V) (X : ℝ) : Prop :=
  ∀ q ∈ window X, matchesClass hs a q → z.split = true → (φ q).domRestrict B₀ = ρ

theorem joint_empty (hs : OddSupport S) (a : Label S) (z : Targets) (ρ : Dual F B₀)
    (φ : ℕ → Dual F V) (hr : consistent hs a z ρ φ X) (hz : rate z ρ = 0) :
    (window X).filter (jointClass hs a z φ) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨ht, hm, hp⟩ := mem_filter.mp hq
  exact (ne_of_gt (success_positive z (hr q ht hm) hp)) hz

end TwistCompatibility.Elliptic.Analytic
