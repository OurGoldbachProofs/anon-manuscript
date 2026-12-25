import AlgebraicLifting.OddTensor.SylowCancellation
import AlgebraicLifting.OddTensor.Bridge

/-! An orbit that avoids the first position provides a full rank-one counterfamily. -/
noncomputable section
namespace AlgebraicLifting.OddTensor

open MulAction MvPolynomial
open scoped Classical
variable {d : ℕ} {A K : Type} [Field K] {G : Subgroup (Equiv.Perm (Fin (d+1)))}

/-- Constancy of a word is tested on only one orbit. -/
def restrictedDiagonal (G : Subgroup (Equiv.Perm (Fin (d+1)))) (j : Fin (d+1))
    (a : Fin (d+1) → A) : MvPolynomial A K :=
  if ∀ g : G, a (g.val j) = a j then X (a j) else 0

theorem restrictedDiagonal_linear (j : Fin (d+1)) (a : Fin (d+1) → A) :
    (restrictedDiagonal G j a : MvPolynomial A K).IsHomogeneous 1 := by
  unfold restrictedDiagonal
  split
  · exact isHomogeneous_X K _
  · exact isHomogeneous_zero A K _

theorem restrictedDiagonal_invariant (j : Fin (d+1)) :
    PositionInvariant G (restrictedDiagonal G j : (Fin (d+1) → A) → MvPolynomial A K) := by
  intro a g
  unfold restrictedDiagonal
  by_cases ha : ∀ h : G, a (h.val j) = a j
  · have h' (h : G) : (a ∘ g.val) (h.val j) = (a ∘ g.val) j :=
      (ha (g * h)).trans (ha g).symm
    rw [ite_eq_left h', ite_eq_left ha, Function.comp_apply, ha g]
  · have h' : ¬∀ h : G, (a ∘ g.val) (h.val j) = (a ∘ g.val) j := by
      intro h
      apply ha
      intro k
      have he (u : G) : a (u.val j) = (a ∘ g.val) j := by
        have hgu : a ((g * (g⁻¹ * u)).val j) = (a ∘ g.val) j := h (g⁻¹ * u)
        simpa only [mul_inv_cancel_left] using hgu
      exact (he k).trans (he 1).symm
    rw [ite_eq_right h', ite_eq_right ha]

theorem restrictedDiagonal_pure (j : Fin (d+1)) (i : A) :
    restrictedDiagonal G j (fun _ => i) = (X i : MvPolynomial A K) := by
  simp [restrictedDiagonal]

theorem restrictedDiagonal_row {j : Fin (d+1)} (hj : j ∉ orbit G (0 : Fin (d+1)))
    (i k : A) (b : Fin d → A) :
    restrictedDiagonal G j (Fin.cons i b) =
      (restrictedDiagonal G j (Fin.cons k b) : MvPolynomial A K) := by
  have h (g : G) : g.val j ≠ 0 := by
    intro e
    exact hj (orbit_eq_iff.mp (orbit_eq_iff.mpr (show (0 : Fin (d+1)) ∈ orbit G j from
      ⟨g, e⟩)).symm)
  have he (l : Fin (d+1)) (hl : l ≠ 0) :
      Fin.cons (α := fun _ => A) i b l = Fin.cons (α := fun _ => A) k b l := by
    cases l using Fin.cases with
    | zero => exact False.elim (hl rfl)
    | succ l => simp
  simp only [restrictedDiagonal, he j (h 1), fun g => he _ (h g)]

theorem restrictedDiagonal_rank [Fintype A] [Nonempty A] {j : Fin (d+1)}
    (hj : j ∉ orbit G (0 : Fin (d+1))) {E : Type} [Field E] [Algebra K E] (t : A → E) :
    (flat (aeval t ∘ (restrictedDiagonal G j : _ → MvPolynomial A K))).rank ≤ 1 := by
  let M := flat (aeval t ∘ (restrictedDiagonal G j : _ → MvPolynomial A K))
  let k : A := Classical.arbitrary A
  have h (i : A) : M.row i = M.row k := by
    funext b
    simp only [M, Matrix.row_apply, flat, Matrix.of_apply, Function.comp_apply,
      restrictedDiagonal_row hj i k b]
  have he : Set.range M.row = {M.row k} := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi.symm.trans (h i), fun hx =>
      ⟨k, (show x = M.row k from hx).symm⟩⟩
  change M.rank ≤ 1
  rw [Matrix.rank_eq_finrank_span_row, he]
  exact (finrank_span_le_ncard _ (Set.finite_singleton _)).trans (by simp)

theorem exists_intransitive_pencil [Fintype A] [Nonempty A]
    (h : ¬IsPretransitive G (Fin (d+1))) :
    ∃ T : (Fin (d+1) → A) → MvPolynomial A K,
      (∀ a, (T a).IsHomogeneous 1) ∧ PositionInvariant G T ∧ (∀ i, T (fun _ => i) = X i) ∧
      ∀ (E : Type) [Field E] [Algebra K E] (t : A → E), (flat (aeval t ∘ T)).rank ≤ 1 := by
  rw [isPretransitive_iff_orbit_eq_univ (0 : Fin (d+1)), Set.eq_univ_iff_forall] at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  exact ⟨restrictedDiagonal G j, restrictedDiagonal_linear j, restrictedDiagonal_invariant j,
    restrictedDiagonal_pure j, fun _ _ _ => restrictedDiagonal_rank hj⟩

end AlgebraicLifting.OddTensor
