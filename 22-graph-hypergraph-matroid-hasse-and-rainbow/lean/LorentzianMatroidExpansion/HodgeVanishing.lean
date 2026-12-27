module
public import LorentzianMatroidExpansion.HodgeLinks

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

/-- Weighted degree on a link. Zero extension allows one common index type. -/
def mass (t : T) (a : S) : ℝ := X.w a * X.D t a ^ 2

theorem mass_total (t : T) : ∑ a, X.mass t a = X.u t := X.lower_weight t

theorem signed_cube (t : T) (a : S) : X.D t a ^ 2 * X.D t a = X.D t a := by
  by_cases h : X.D t a = 0
  · simp [h]
  rw [X.D_unit t a h, one_mul]

theorem local_mean (t : T) (f : S → ℝ) :
    ∑ a, X.mass t a * X.localize t f a = X.u t * dual X.D X.u X.w f t := by
  change ∑ a, X.w a * X.D t a ^ 2 * (X.D t a * f a) =
    X.u t * (∑ a, X.w a * X.D t a / X.u t * f a)
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  have ht := (X.u_pos t).ne'
  rw [← mul_assoc, mul_assoc (X.w a), X.signed_cube]
  field_simp

theorem local_norm (f : S → ℝ) :
    ∑ t, pair (X.mass t) (X.localize t f) (X.localize t f) =
      (k + 1 : ℝ) * pair X.w f f := by
  unfold pair
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← X.count a, sum_mul]
  apply sum_congr rfl
  intro t _
  unfold localize mass
  by_cases h : X.D t a = 0
  · simp [h]
  rw [X.D_unit t a h]
  calc
    _ = X.D t a ^ 2 * (X.w a * f a * f a) := by ring
    _ = _ := by rw [X.D_unit t a h]

theorem centered_norm (t : T) (g : S → ℝ) (m : ℝ)
    (hm : ∑ a, X.mass t a * g a = X.u t * m) :
    pair (X.mass t) (fun a => g a - m) (fun a => g a - m) =
      pair (X.mass t) g g - X.u t * m * m := by
  calc
    _ = pair (X.mass t) g g - (∑ a, X.mass t a * g a) * (2*m)
        + (∑ a, X.mass t a) * m ^ 2 := by
      simp only [pair, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [hm, X.mass_total]; ring

variable [DecidableEq S]

def transition (t : T) (g : S → ℝ) (a : S) : ℝ :=
  (∑ b, X.edge t a b * g b) / X.mass t a

theorem stochastic (t : T) (a : S) (ha : X.D t a ≠ 0) :
    X.transition t (fun _ => 1) a = 1 := by
  simp only [transition, mul_one, X.degree, mass, X.D_unit t a ha]
  exact div_self (X.w_pos a).ne'

theorem rayleigh (t : T) (g : S → ℝ) :
    pair (X.mass t) (X.transition t g) g = X.adjacency t g := by
  apply sum_congr rfl
  intro a _
  by_cases h : X.D t a = 0
  · simp [mass, edge, h]
  have hp : X.mass t a ≠ 0 := by
    rw [mass, X.D_unit t a h, mul_one]
    exact (X.w_pos a).ne'
  rw [transition, mul_div_cancel₀ _ hp, sum_mul]
  apply sum_congr rfl
  intro b _
  ring

theorem centered_adjacency (t : T) (g : S → ℝ) (m : ℝ)
    (hm : ∑ a, X.mass t a * g a = X.u t * m) :
    X.adjacency t (fun a => g a - m) = X.adjacency t g - X.u t * m * m := by
  have h₁ : ∑ a, ∑ b, X.edge t a b * g a = X.u t * m := by
    simp only [← sum_mul, X.degree]
    exact hm
  have h₂ : ∑ a, ∑ b, X.edge t a b * g b = X.u t * m := by
    rw [sum_comm]
    simp only [← sum_mul]
    rw [← hm]
    apply sum_congr rfl
    intro b _
    rw [mass, ← X.degree]
    congr 1
    apply sum_congr rfl
    intro a _
    exact X.edge_symm t a b
  calc
    _ = X.adjacency t g - (∑ a, ∑ b, X.edge t a b * g a) * m
        - (∑ a, ∑ b, X.edge t a b * g b) * m + (∑ a, ∑ b, X.edge t a b) * m ^ 2 := by
      simp only [adjacency, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      ring
    _ = _ := by rw [h₁, h₂, X.volume]; ring

/-- One-sided second eigenvalue bound of each normalized link walk. -/
def LinkBound (l : ℝ) : Prop :=
  ∀ (t : T) (g : S → ℝ), ∑ a, X.mass t a * g a = 0 →
    pair (X.mass t) (X.transition t g) g ≤ l * pair (X.mass t) g g

theorem link_inequality {l : ℝ} (hl : X.LinkBound l) (t : T) (f : S → ℝ) :
    X.adjacency t (X.localize t f) ≤
      l * pair (X.mass t) (X.localize t f) (X.localize t f)
      + (1 - l) * (X.u t * dual X.D X.u X.w f t * dual X.D X.u X.w f t) := by
  let m := dual X.D X.u X.w f t
  have h := hl t (fun a => X.localize t f a - m) (by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, X.local_mean, X.mass_total, m, sub_self])
  rw [X.rayleigh, X.centered_adjacency t _ _ (X.local_mean t f),
    X.centered_norm t _ _ (X.local_mean t f)] at h
  linarith only [h]

theorem coercivity {l : ℝ} (hl : X.LinkBound l) (f : S → ℝ) :
    (1 - ((k : ℝ) + 1) * l) * pair X.w f f ≤
      pair X.v (cob X.E f) (cob X.E f) +
      (1 - l) * pair X.u (dual X.D X.u X.w f) (dual X.D X.u X.w f) := by
  have h := sum_le_sum (s := univ) (fun t _ => X.link_inequality hl t f)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, X.local_norm] at h
  rw [X.garland]
  unfold pair at h ⊢
  linarith only [h]

theorem harmonic_vanish {l : ℝ} (hl : X.LinkBound l) (hgap : l < 1 / ((k : ℝ) + 1))
    (f : S → ℝ) (hf : X.laplacian f = 0) : f = 0 := by
  by_contra hn
  have hpos : (0 : ℝ) < k + 1 := by exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  have hlt : 0 < 1 - ((k : ℝ) + 1) * l :=
    sub_pos.mpr (by rw [mul_comm]; exact (lt_div_iff₀ hpos).mp hgap)
  obtain ⟨hd, he⟩ := (X.harmonic f).mp hf
  have h := X.coercivity hl f
  rw [hd, he, pair_zero, pair_zero, mul_zero, add_zero] at h
  exact (mul_pos hlt (pair_pos X.w X.w_pos hn)).not_ge h

/-- Every closed k-cochain is exact for the strict Garland threshold. -/
theorem cohomology_vanish {l : ℝ} (hl : X.LinkBound l) (hgap : l < 1 / ((k : ℝ) + 1)) :
    LinearMap.ker (cob X.E) = LinearMap.range (cob X.D) := by
  apply X.exact_of_injective
  intro f g h
  apply sub_eq_zero.mp
  exact X.harmonic_vanish hl hgap (f - g) (by rw [map_sub, h, sub_self])

end Window

end LorentzianMatroidExpansion.Hodge
