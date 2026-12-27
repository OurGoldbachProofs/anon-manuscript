module
public import LorentzianMatroidExpansion.HodgeCochains

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion.Hodge

open Finset

namespace Window

variable {k : ℕ} {T S R : Type*} [Fintype T] [Fintype S] [Fintype R]
  (X : Window k T S R)

/-- Signed Gram matrix of the upper coboundary. -/
def gram (a b : S) : ℝ := ∑ r, X.v r * X.E a r * X.E b r

theorem gram_diag (a : S) : X.gram a a = X.w a := by
  simpa only [gram, mul_assoc, sq] using X.upper_weight a

theorem gram_symm (a b : S) : X.gram a b = X.gram b a := by
  unfold gram
  apply sum_congr rfl
  intro r _
  ring

theorem gram_cancel (t : T) (a : S) : ∑ b, X.D t b * X.gram a b = 0 := by
  simp only [gram, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro r _
  rw [← mul_zero (X.v r * X.E a r), ← X.signed_cancel t r, mul_sum]
  apply sum_congr rfl
  intro b _
  ring

theorem gram_meet (a b : S) (hne : a ≠ b) (h : X.gram a b ≠ 0) :
    ∑ t, X.D t a ^ 2 * X.D t b ^ 2 = 1 := by
  obtain ⟨r, ha, hb⟩ : ∃ r, X.E a r ≠ 0 ∧ X.E b r ≠ 0 := by
    by_contra hn
    apply h
    apply sum_eq_zero
    intro r _
    by_cases h₁ : X.E a r = 0
    · simp [h₁]
    · have h₂ : X.E b r = 0 := by
        by_contra h₂
        exact hn ⟨r, h₁, h₂⟩
      simp [h₂]
  obtain ⟨t, ht, hu⟩ := X.meet a b r hne ha hb
  rw [sum_eq_single t, X.D_unit t a ht.1, X.D_unit t b ht.2, one_mul]
  · intro s _ hs
    by_cases h₁ : X.D s a = 0
    · simp [h₁]
    · have h₂ : X.D s b = 0 := by
        by_contra h₂
        exact hs (hu s ⟨h₁, h₂⟩)
      simp [h₂]
  · simp

theorem gram_energy (f : S → ℝ) :
    pair X.v (cob X.E f) (cob X.E f) = ∑ a, ∑ b, X.gram a b * f a * f b := by
  change ∑ r, X.v r * (∑ a, X.E a r * f a) * (∑ b, X.E b r * f b) = _
  simp only [gram, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro r _
  ring

theorem opposite (t : T) (r : R) (a b : S) (hne : a ≠ b)
    (ha : X.D t a * X.E a r ≠ 0) (hb : X.D t b * X.E b r ≠ 0) :
    X.D t b * X.E b r = -(X.D t a * X.E a r) := by
  obtain ⟨c, _, hc, hu⟩ := X.diamond t r a ha
  have : b = c := by
    by_contra h
    exact hb (hu b hne.symm h)
  rw [this, hc]

variable [DecidableEq S]

/-- Link edges are extended by zero outside the star of the lower face. -/
def edge (t : T) (a b : S) : ℝ :=
  if a = b then 0 else -(X.D t a * X.D t b * X.gram a b)

theorem edge_symm (t : T) (a b : S) : X.edge t a b = X.edge t b a := by
  unfold edge
  simp only [eq_comm (a := a) (b := b), X.gram_symm a b, mul_comm (X.D t a)]

/-- Each upper face through the two distinct link vertices contributes its
positive mass once. -/
theorem edge_weight (t : T) (a b : S) (hne : a ≠ b) :
    X.edge t a b = ∑ r, if X.D t a * X.E a r ≠ 0 ∧ X.D t b * X.E b r ≠ 0
      then X.v r else 0 := by
  simp only [edge, ite_eq_right hne, gram, mul_sum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro r _
  have factor :
      -(X.D t a * X.D t b * (X.v r * X.E a r * X.E b r)) =
      -(X.v r * (X.D t a * X.E a r) * (X.D t b * X.E b r)) := by ring
  rw [factor]
  by_cases ha : X.D t a * X.E a r = 0
  · simp [ha]
  by_cases hb : X.D t b * X.E b r = 0
  · simp [hb]
  rw [ite_eq_left ⟨ha, hb⟩, X.opposite t r a b hne ha hb]
  have hq : (X.D t a * X.E a r) ^ 2 = 1 := by
    rw [mul_pow, X.D_unit t a (left_ne_zero_of_mul ha),
      X.E_unit a r (right_ne_zero_of_mul ha), one_mul]
  rw [mul_neg, neg_neg, mul_assoc, ← sq, hq, mul_one]

theorem edge_nonneg (t : T) (a b : S) : 0 ≤ X.edge t a b := by
  by_cases h : a = b
  · simp [edge, h]
  rw [X.edge_weight t a b h]
  apply sum_nonneg
  intro r _
  split
  · exact (X.v_pos r).le
  · exact le_rfl

theorem edge_split (t : T) (a b : S) :
    X.edge t a b = (if a = b then X.w a * X.D t a ^ 2 else 0) -
      X.D t a * (X.D t b * X.gram a b) := by
  by_cases h : a = b
  · subst b
    simp only [edge, ↓reduceIte, X.gram_diag]
    ring
  · simp [edge, h, mul_assoc]

theorem degree (t : T) (a : S) : ∑ b, X.edge t a b = X.w a * X.D t a ^ 2 := by
  simp only [X.edge_split, sum_sub_distrib, ← mul_sum, X.gram_cancel, mul_zero, sub_zero]
  simp

theorem volume (t : T) : ∑ a, ∑ b, X.edge t a b = X.u t := by
  simp only [X.degree, X.lower_weight]

/-- Cancellation of off-diagonal coefficients over all links. -/
theorem edge_localize (a b : S) :
    ∑ t, X.edge t a b * X.D t a * X.D t b =
      (if a = b then X.w a else 0) - X.gram a b := by
  by_cases h : a = b
  · subst b
    simp [edge, X.gram_diag]
  simp only [edge, ite_eq_right h, zero_sub]
  by_cases hab : X.gram a b = 0
  · simp [hab]
  rw [← one_mul (-X.gram a b), ← X.gram_meet a b h hab, sum_mul]
  apply sum_congr rfl
  intro t _
  ring

def localize (t : T) (f : S → ℝ) (a : S) : ℝ := X.D t a * f a

def adjacency (t : T) (g : S → ℝ) : ℝ := ∑ a, ∑ b, X.edge t a b * g a * g b

/-- The upper energy is the middle norm minus the total signed link pairing. -/
theorem garland (f : S → ℝ) :
    pair X.v (cob X.E f) (cob X.E f) =
      pair X.w f f - ∑ t, X.adjacency t (X.localize t f) := by
  rw [X.gram_energy, eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
  unfold adjacency localize
  rw [sum_comm, pair, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  have diag : X.w a * f a * f a =
      ∑ b, (if a = b then X.w a else 0) * f a * f b := by
    simp [ite_mul]
  rw [diag, ← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  rw [← sub_mul, ← sub_mul, ← X.edge_localize a b, sum_mul, sum_mul]
  apply sum_congr rfl
  intro t _
  ring

end Window

end LorentzianMatroidExpansion.Hodge
