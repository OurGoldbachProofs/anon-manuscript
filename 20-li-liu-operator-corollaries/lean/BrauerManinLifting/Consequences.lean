import BrauerManinLifting.Affine
import BrauerManinLifting.Symbols

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BrauerManinLifting
namespace Consequences
open Submodule
variable {A E K I : Type} [TopologicalSpace A] [Field K] [AddCommGroup E]
  [Module K E] [Fintype I]

theorem weak (M : Model A E) (a : I → E) (V : I → Submodule K E)
    (loc : Set.range M.total = Affine.totals a V) (suff : Density M) :
    closure M.diagonal = Set.univ ↔ (∑ i, a i) = 0 ∧ iSup V = ⊥ := by
  rw [suff]
  have one : Cut M = Set.univ ↔ Affine.totals a V ⊆ {0} := by
    rw [← loc,Set.range_subset_iff,Set.eq_univ_iff_forall]
    exact Iff.rfl
  rw [one]
  constructor
  · intro h
    have z : (∑ i, a i) = 0 := h ((Affine.translate a V _).mpr (by simp))
    refine ⟨z,bot_unique ?_⟩
    intro x hx
    exact h ((Affine.translate _ _ _).mpr (by simpa [z] using hx))
  rintro ⟨z,t⟩ x hx
  simpa [Affine.translate,z,t] using hx

theorem obstruction {A B : Type} [Zero B] [TopologicalSpace A] (M : Model A B)
    (reciprocity : M.diagonal ⊆ Cut M) (live : Nonempty A) (x : B)
    (law : ∀ y, M.total y = x) (bad : x ≠ 0) :
    (Set.univ : Set A).Nonempty ∧ Cut M = ∅ ∧ M.diagonal = ∅ := by
  have loss : Cut M = ∅ := by
    ext y
    simp [Cut,law,bad]
  exact ⟨⟨Classical.choice live,Set.mem_univ _⟩,loss,
    Set.eq_empty_of_subset_empty (loss ▸ reciprocity)⟩

theorem local_failure {A B : Type} [Zero B] [TopologicalSpace A] (M : Model A B)
    (empty : IsEmpty A) : Cut M = ∅ ∧ ¬ (Set.univ : Set A).Nonempty := by
  constructor
  · exact Set.eq_empty_of_forall_notMem fun x => isEmptyElim x
  rintro ⟨x,_⟩
  exact isEmptyElim x

theorem chatelet {d : ℚ} {P : Polynomial ℚ} {M : Model A E}
    (data : CTSSD d P M) (a : I → E) (V : I → Submodule K E)
    (loc : Set.range M.total = Affine.totals a V) :
    (∃ x y z : ℚ, y^2-d*z^2 = P.eval x) ↔
      ∀ f : Module.Dual K E, f ∈ (iSup V).dualAnnihilator → ∑ i, f (a i) = 0 := by
  rw [← data.points,Affine.soluble M a V loc data.approximation,
    ← Affine.zero,Affine.duality]

theorem norm {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    {c : ℚ} {M : Model A E} (data : Sansuc L c M)
    (a : I → E) (V : I → Submodule K E) (loc : Set.range M.total = Affine.totals a V) :
    (¬ ∃ x : L, Algebra.norm ℚ x = c) ↔
      ∃ f : Module.Dual K E, f ∈ (iSup V).dualAnnihilator ∧ ∑ i, f (a i) = 1 := by
  rw [← data.points,Affine.soluble M a V loc data.approximation,
    ← Affine.zero,Affine.obstruction]

theorem simultaneous (S : Finset ℕ) (support : S ⊆ Symbols.pool) :
    let m := ∏ p ∈ S, p
    Surface.tables m 0 1 (fun _ => 0) ∧
    (∀ a b f, Surface.tables m a b f → a+b+∑ p ∈ S, f p ≠ 0) ∧
    Nat.card ↥(Symbols.equations (Symbols.leaves (fun i : ↥S => i.val) 3)) = 1 ∧
    Nat.card ↥(Symbols.equations (Symbols.leaves (fun i : ↥S => i.val) 5)) = 2 := by
  have h (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p % 8 = 1 := by
    have v := support hp
    simp [Symbols.pool] at v
    rcases v with rfl|rfl|rfl|rfl
    · exact ⟨Examples.base_prime,by decide⟩
    · exact ⟨Examples.moving_primes.1,by decide⟩
    · exact ⟨Examples.moving_primes.2.1,by decide⟩
    exact ⟨Examples.moving_primes.2.2,by decide⟩
  obtain ⟨a,b,_⟩ := Coupling.simultaneous S h
  exact ⟨a,b,Symbols.linked S support⟩

end Consequences

end BrauerManinLifting
