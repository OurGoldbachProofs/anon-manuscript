import AlgebraicLifting.MixedVolume.Basic

/-! # Compactness and lattice translations -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open scoped Pointwise
open MeasureTheory
variable {ι : Type} [Fintype ι]

theorem latticeFinite {Q : Set (ι → ℝ)} (hQ : IsCompact Q) :
    Finite {x : ι → ℕ // embed x ∈ Q} := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hQ.isBounded
  have bound (x : ι → ℕ) (hx : embed x ∈ Q) (i : ι) : x i ≤ ⌈C⌉₊ := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (le_abs_self _).trans
      ((norm_le_pi_norm (embed x) i).trans ((hC _ hx).trans (Nat.le_ceil _)))
  let f (x : {x : ι → ℕ // embed x ∈ Q}) (i : ι) : Fin (⌈C⌉₊ + 1) :=
    ⟨x.val i, Nat.lt_succ_of_le (bound _ x.property i)⟩
  exact Finite.of_injective f (fun _ _ h =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

theorem mixedVolume_translate (P : ι → Set (ι → ℝ)) (v : ι → ι → ℝ) :
    mixedVolume (fun i => {v i} + P i) = mixedVolume P := by
  classical
  have hs (s : Finset ι) : (∑ i ∈ s, ({v i} : Set (ι → ℝ))) = {∑ i ∈ s, v i} := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, ih, Set.singleton_add_singleton, Finset.sum_insert hi]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_add_distrib, hs, Set.singleton_add, Measure.real, Measure.real]
  exact congrArg (fun y : ENNReal => _ * y.toReal)
    (measure_vadd volume (∑ i ∈ s, v i) (∑ i ∈ s, P i))

end AlgebraicLifting.MixedVolume
