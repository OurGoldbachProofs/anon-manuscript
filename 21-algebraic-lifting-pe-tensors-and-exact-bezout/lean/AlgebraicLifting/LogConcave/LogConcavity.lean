import AlgebraicLifting.LogConcave.AllDimensions
import AlgebraicLifting.LogConcave.Sequence

/-! Unrestricted Alexandrov–Fenchel and the normalized two-body sequence. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open Finset MeasureTheory MixedVolume AlgebraicLifting.Convex Filter Topology Function
open scoped Pointwise
variable {n : ℕ} {ρ : Type}


/-- Any list of fixed nonempty compact convex sets, with no dimension,
smoothness or generic-position hypotheses on the sets. -/
theorem mixed_alexandrov_fenchel {F : Fin n → Shape (n+2)} {P Q : Shape (n+2)}
    (h : ∀ j, Body (F j)) (p : Body P) (q : Body Q) :
    mixedVolume (Fin.cons P (Fin.cons P F)) * mixedVolume (Fin.cons Q (Fin.cons Q F)) ≤
      mixedVolume (Fin.cons P (Fin.cons Q F)) ^ 2 := by
  have e := all_dimensions n F h P p P p Q q
  unfold quad slots at e
  linarith only [e]

theorem two_choices (P Q : Shape n) (b : Fin n → Bool) :
    mixedVolume (fun i => if b i then Q else P) =
      mixedCoeff P Q (∑ i, if b i then 1 else 0) := by
  rw [← card_filter, mixedCoeff_card]
  apply congrArg (mixedVolume (ι := Fin n))
  funext i
  simp [pattern]

theorem slot_coeff (P Q : Shape (n+2)) (s : Finset (Fin n)) (a b : Bool) :
    slots (fun i => if i ∈ s then Q else P) (if a then Q else P) (if b then Q else P) =
      mixedCoeff P Q ((if a then 1 else 0) + ((if b then 1 else 0) + s.card)) := by
  let t : Fin (n+2) → Bool := Fin.cons a (Fin.cons b (fun i => decide (i ∈ s)))
  have hc : (∑ i, if t i then 1 else 0 : ℕ) =
      (if a then 1 else 0) + ((if b then 1 else 0) + s.card) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [t, Fin.cons_zero, Fin.cons_succ, decide_eq_true_eq]
    simp
  rw [← hc, ← two_choices, slots]
  apply congrArg (mixedVolume (ι := Fin (n+2)))
  funext k
  refine Fin.cases rfl (fun i => ?_) k
  refine Fin.cases rfl (fun j => ?_) i
  simp only [t, Fin.cons_succ, decide_eq_true_eq]

theorem adjacent {P Q : Shape (n+2)} (p : Body P) (q : Body Q) (s : Finset (Fin n)) :
    term P Q s.card * term P Q (s.card + 2) ≤ term P Q (s.card + 1) ^ 2 := by
  have h := mixed_alexandrov_fenchel
    (F := fun i => if i ∈ s then Q else P) (fun _ => by split <;> assumption) p q
  have h₀ := slot_coeff P Q s false false
  have h₁ := slot_coeff P Q s false true
  have h₂ := slot_coeff P Q s true true
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, ← add_assoc, Nat.add_comm 1 s.card,
    slots] at h₀ h₁ h₂
  rw [h₀, h₁, h₂] at h
  exact normalize h

/-- All interior indices. The term at k is the mixed volume with k copies of
Q and m-k copies of P divided by m factorial. -/
theorem log_concave {m k : ℕ} (hm : 2 ≤ m) {P Q : Set (Fin m → ℝ)}
    (p : Body P) (q : Body Q) (hk : 1 ≤ k) (hl : k < m) :
    term P Q (k-1) * term P Q (k+1) ≤ term P Q k ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (show k-1 ≤ #(univ : Finset (Fin d)) by
    rw [card_univ, Fintype.card_fin]; omega)
  have h := adjacent p q s
  rw [hs, show k-1+2 = k+1 by omega, Nat.sub_add_cancel hk] at h
  exact h

end AlgebraicLifting.LogConcave
