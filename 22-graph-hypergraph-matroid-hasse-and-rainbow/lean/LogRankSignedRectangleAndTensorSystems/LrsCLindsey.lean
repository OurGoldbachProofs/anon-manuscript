import LogRankSignedRectangleAndTensorSystems.LrsBase
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type}

noncomputable def cutSum (M : Matrix X Y ℝ) (A : Finset X) (B : Finset Y) : ℝ :=
  ∑ y ∈ B, ∑ x ∈ A, M x y

-- A bound on the squared operator norm, expressed without square roots.
def SpectralBudget [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) (L : ℝ) : Prop :=
  ∀ f : X → ℝ, ∑ y, (∑ x, f x * M x y) ^ 2 ≤ L * ∑ x, f x ^ 2

theorem spectralCut [Fintype X] [Fintype Y] {M : Matrix X Y ℝ} {L : ℝ}
    (h : SpectralBudget M L) (A : Finset X) (B : Finset Y) :
    cutSum M A B ^ 2 ≤ L * (A.card : ℝ) * B.card := by
  classical
  have hu : ∑ y, (∑ x ∈ A, M x y) ^ 2 ≤ L * (A.card : ℝ) := by
    have e := h (fun x => if x ∈ A then 1 else 0)
    have re : ∀ y, ∑ x, (if x ∈ A then (1 : ℝ) else 0) * M x y = ∑ x ∈ A, M x y := by
      intro y
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    have fe : ∑ x, (if x ∈ A then (1 : ℝ) else 0) ^ 2 = A.card := by
      simp [ite_pow]
    simp_rw [re, fe] at e
    exact e
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun y => (∑ x ∈ A, M x y) ^ 2)
    (Finset.subset_univ B) (fun _ _ _ => sq_nonneg _)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq B (fun y => ∑ x ∈ A, M x y) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (hs.trans hu) (Nat.cast_nonneg _))

theorem orthogonalBudget [Fintype X] [Fintype Y] [DecidableEq X]
    {M : Matrix X Y ℝ} {L : ℝ}
    (ho : ∀ x z, ∑ y, M x y * M z y = if x = z then L else 0) :
    SpectralBudget M L := by
  intro f
  suffices ∑ y, (∑ x, f x * M x y) ^ 2 = L * ∑ x, f x ^ 2 from this.le
  calc
    _ = ∑ y, ∑ x, ∑ z, f x * f z * (M x y * M z y) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      ring
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ho]
      simp [mul_ite]
      ring

theorem lindseyCut [Fintype X] [Fintype Y] [DecidableEq X]
    {H : Matrix X Y ℝ} (ho : ∀ i j, ∑ y, H i y * H j y =
      if i = j then (Fintype.card Y : ℝ) else 0) (A : Finset X) (B : Finset Y) :
    cutSum H A B ^ 2 ≤ (Fintype.card Y : ℝ) * A.card * B.card :=
  spectralCut (orthogonalBudget ho) A B

theorem monochromeSpectralArea [Fintype X] [Fintype Y] {M : Matrix X Y ℝ}
    {L c : ℝ} (hl : 0 ≤ L) (h : SpectralBudget M L) {A : Finset X} {B : Finset Y}
    (hm : ∀ x ∈ A, ∀ y ∈ B, M x y = c) :
    (A.card : ℝ) * B.card * c ^ 2 ≤ L := by
  have hs : cutSum M A B = (A.card : ℝ) * B.card * c := by
    unfold cutSum
    calc
      _ = ∑ _y ∈ B, ∑ _x ∈ A, c :=
        Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun x hx => hm x hx y hy
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hp : 0 ≤ (A.card : ℝ) * B.card := by positivity
  rcases hp.eq_or_lt with he | he
  · rw [← he, zero_mul]; exact hl
  · have hu := spectralCut h A B
    rw [hs] at hu
    apply le_of_mul_le_mul_left _ he
    linarith only [hu]

end LogRankSignedRectangleAndTensorSystems
