import TwistCompatibility.Genus2.MumfordV6.Good

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Tree

open PadicGeneral PadicGeneral.Mumford Elliptic.Odd Module
variable {p : ℕ} [Fact p.Prime]

def One (r : Fin 5 → ℚ_[p]) : Prop :=
  ∃ R : ℝ, ‖r 0-r 1‖ < R ∧ (∀ i j : Fin 5, i < j → 2 ≤ j.val → ‖r i-r j‖ = R)

def Two (r : Fin 5 → ℚ_[p]) : Prop :=
  ∃ R S : ℝ, R ≤ S ∧ ‖r 0-r 1‖ < R ∧ ‖r 2-r 3‖ < R ∧
    (∀ i j : Fin 5, i.val < 2 → 2 ≤ j.val → j.val < 4 → ‖r i-r j‖ = R) ∧
    (∀ i : Fin 5, i.val < 4 → ‖r i-r 4‖ = S)

def Three (r : Fin 5 → ℚ_[p]) : Prop :=
  ∀ i : Fin 5, i.val < 3 → ∀ j : Fin 5, 3 ≤ j.val → ‖r i-r 0‖ < ‖r 0-r j‖

theorem perm_mem {r : Fin 5 → ℚ_[p]} {d : ℚ_[p]} (e : Equiv.Perm (Fin 5)) {z : Five}
    (hz : z ∈ image (r ∘ e) d) : z ∘ e.symm ∈ image r d := by
  induction hz using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨x,y,hy,h,hb⟩ := hb
    apply Submodule.subset_span
    refine ⟨x,y,?_,?_,?_⟩
    · rw [hy,rhs,rhs,← Equiv.prod_comp e (fun i => x-r i)]
      rfl
    · exact (Equiv.sum_comp e.symm b).trans h
    intro i hi
    have he : (r ∘ e) (e.symm i) = r i := by simp
    exact (hb (e.symm i) (he.symm ▸ hi)).trans (by rw [he])
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha

end TwistCompatibility.Genus2.MumfordV6.Tree
