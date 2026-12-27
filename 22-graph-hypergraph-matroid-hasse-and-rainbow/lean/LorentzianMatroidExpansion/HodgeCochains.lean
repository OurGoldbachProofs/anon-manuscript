module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion.Hodge

open Finset

/-- Incidence data from dimensions k−1, k and k+1. The signs are those
of an orientation. The two intermediate faces of any interval of length two
have opposite composite signs. Weights use the descending sum convention. -/
structure Window (k : ℕ) (T S R : Type*) [Fintype T] [Fintype S] [Fintype R] where
  D : T → S → ℝ
  E : S → R → ℝ
  u : T → ℝ
  w : S → ℝ
  v : R → ℝ
  u_pos : ∀ t, 0 < u t
  w_pos : ∀ a, 0 < w a
  v_pos : ∀ r, 0 < v r
  D_unit : ∀ t a, D t a ≠ 0 → D t a ^ 2 = 1
  E_unit : ∀ a r, E a r ≠ 0 → E a r ^ 2 = 1
  count : ∀ a, ∑ t, D t a ^ 2 = (k : ℝ) + 1
  lower_weight : ∀ t, ∑ a, w a * D t a ^ 2 = u t
  upper_weight : ∀ a, ∑ r, v r * E a r ^ 2 = w a
  diamond : ∀ t r a, D t a * E a r ≠ 0 →
    ∃ b, b ≠ a ∧ D t b * E b r = -(D t a * E a r) ∧
      ∀ c, c ≠ a → c ≠ b → D t c * E c r = 0
  meet : ∀ a b r, a ≠ b → E a r ≠ 0 → E b r ≠ 0 → ∃! t, D t a ≠ 0 ∧ D t b ≠ 0

variable {T S R : Type*} [Fintype T] [Fintype S] [Fintype R]

/-- The weighted pairing of cochains, in the chosen orientations. -/
def pair (u f g : T → ℝ) : ℝ := ∑ t, u t * f t * g t

theorem pair_nonneg (u : T → ℝ) (hu : ∀ t, 0 < u t) (f : T → ℝ) :
    0 ≤ pair u f f := by
  apply sum_nonneg
  intro t _
  rw [mul_assoc]
  exact mul_nonneg (hu t).le (mul_self_nonneg _)

theorem pair_pos (u : T → ℝ) (hu : ∀ t, 0 < u t) {f : T → ℝ} (hf : f ≠ 0) :
    0 < pair u f f := by
  obtain ⟨t, ht⟩ : ∃ t, f t ≠ 0 := Function.ne_iff.mp hf
  apply sum_pos'
  · intro a _
    rw [mul_assoc]
    exact mul_nonneg (hu a).le (mul_self_nonneg _)
  · refine ⟨t, mem_univ _, ?_⟩
    rw [mul_assoc]
    exact mul_pos (hu t) (mul_self_pos.mpr ht)

theorem pair_symm (u f g : T → ℝ) : pair u f g = pair u g f := by
  unfold pair
  apply sum_congr rfl
  intros
  ring

theorem pair_add (u f g h : T → ℝ) : pair u (f + g) h = pair u f h + pair u g h := by
  simp only [pair, Pi.add_apply, mul_add, add_mul, sum_add_distrib]

theorem pair_zero (u f : T → ℝ) : pair u 0 f = 0 := by simp [pair]

def cob (D : T → S → ℝ) : (T → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun f a := ∑ t, D t a * f t
  map_add' f g := by ext a; simp [mul_add, sum_add_distrib]
  map_smul' c f := by ext a; simp [mul_sum, mul_left_comm]

def dual (D : T → S → ℝ) (u : T → ℝ) (w : S → ℝ) :
    (S → ℝ) →ₗ[ℝ] (T → ℝ) :=
  cob (fun a t => w a * D t a / u t)

theorem adjunction (D : T → S → ℝ) (u : T → ℝ) (w : S → ℝ) (hu : ∀ t, 0 < u t)
    (g : S → ℝ) (f : T → ℝ) : pair u (dual D u w g) f = pair w g (cob D f) := by
  change ∑ t, u t * (∑ a, w a * D t a / u t * g a) * f t =
    ∑ a, w a * g a * (∑ t, D t a * f t)
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro t _
  have ht := (hu t).ne'
  field_simp

namespace Window

variable {k : ℕ} (X : Window k T S R)

theorem signed_cancel (t : T) (r : R) : ∑ a, X.D t a * X.E a r = 0 := by
  by_cases h : ∃ a, X.D t a * X.E a r ≠ 0
  · obtain ⟨a, ha⟩ := h
    obtain ⟨b, hba, hb, hc⟩ := X.diamond t r a ha
    rw [sum_eq_add a b hba.symm (fun c _ h => hc c h.1 h.2)
      (by simp) (by simp), hb, add_neg_cancel]
  · push Not at h
    exact sum_eq_zero (fun a _ => h a)

theorem consecutive (g : T → ℝ) : cob X.E (cob X.D g) = 0 := by
  ext r
  change ∑ a, X.E a r * (∑ t, X.D t a * g t) = 0
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro t _
  rw [← zero_mul (g t), ← X.signed_cancel t r, sum_mul]
  apply sum_congr rfl
  intro a _
  ring

/-- Hodge Laplacian on the middle space. -/
def laplacian : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
  (cob X.D).comp (dual X.D X.u X.w) + (dual X.E X.w X.v).comp (cob X.E)

theorem hodge (f : S → ℝ) :
    pair X.w (X.laplacian f) f =
      pair X.u (dual X.D X.u X.w f) (dual X.D X.u X.w f) +
      pair X.v (cob X.E f) (cob X.E f) := by
  change pair X.w (cob X.D (dual X.D X.u X.w f) + dual X.E X.w X.v (cob X.E f)) f = _
  rw [pair_add, pair_symm X.w (cob X.D _), adjunction _ _ _ X.w_pos,
    adjunction _ _ _ X.u_pos]

theorem harmonic (f : S → ℝ) :
    X.laplacian f = 0 ↔ dual X.D X.u X.w f = 0 ∧ cob X.E f = 0 := by
  constructor
  · intro h
    have hq := X.hodge f
    rw [h, pair_zero] at hq
    constructor
    · by_contra hn
      linarith only [hq, pair_pos X.u X.u_pos hn, pair_nonneg X.v X.v_pos (cob X.E f)]
    · by_contra hn
      linarith only [hq, pair_pos X.v X.v_pos hn, pair_nonneg X.u X.u_pos (dual X.D X.u X.w f)]
  · rintro ⟨hd, he⟩
    simp [laplacian, hd, he]

/-- In finite dimension, injectivity yields a potential by solving the Laplace
equation. Orthogonality kills the coexact part of any closed cochain. -/
theorem exact_of_injective (hinj : Function.Injective X.laplacian) :
    LinearMap.ker (cob X.E) = LinearMap.range (cob X.D) := by
  ext f
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hf
    obtain ⟨g, rfl⟩ := LinearMap.surjective_of_injective hinj f
    have hg : cob X.E (dual X.E X.w X.v (cob X.E g)) = 0 := by
      simpa only [laplacian, LinearMap.add_apply, LinearMap.comp_apply, map_add,
        X.consecutive, zero_add] using hf
    have hz : dual X.E X.w X.v (cob X.E g) = 0 := by
      by_contra hn
      have hp := pair_pos X.w X.w_pos hn
      rw [adjunction _ _ _ X.w_pos, hg, pair_symm, pair_zero] at hp
      exact lt_irrefl _ hp
    refine ⟨dual X.D X.u X.w g, ?_⟩
    simp [laplacian, hz]
  · rintro ⟨g, rfl⟩
    exact X.consecutive g

end Window

end LorentzianMatroidExpansion.Hodge
