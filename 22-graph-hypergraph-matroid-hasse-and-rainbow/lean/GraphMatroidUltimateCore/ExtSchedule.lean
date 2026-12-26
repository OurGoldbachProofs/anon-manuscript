import GraphMatroidUltimateCore.ExtForget
import Mathlib.FieldTheory.Finite.Basic

/-!
A computation on a fixed assignment. Leaves give matrix factors. The disjointness
conditions on a join express that a forgotten switch cannot occur in the other child.
-/

noncomputable section

namespace GraphMatroidUltimate

open ExteriorAlgebra

variable {R : Type*} [CommRing R] {n : ℕ}

/-- `ExtRun M l f x` records processed entries `l`, forgotten switches `f`,
and the current exterior-algebra element `x`. -/
inductive ExtRun (M : Matrix (Fin n) (Fin n) R) :
    List (Fin n × Fin n) → List (Fin n) → ExteriorAlgebra R (ExtSpace R n) → Prop
  | unit : ExtRun M [] [] 1
  | entry (i j : Fin n) :
      ExtRun M [(i, j)] [] (1 + M i j • (ι R (extRow R i) * ι R (extCo R j)))
  | forget {l f x} (i : Fin n) (p : ExtRun M l f x) :
      ExtRun M l (f ++ [i]) (extForget (extRowDual R i) (extCoDual R i) x)
  | join {l k f g x y} (p : ExtRun M l f x) (q : ExtRun M k g y)
      (hk : extAway f k) (hl : extAway g l) : ExtRun M (l ++ k) (g ++ f) (x * y)

variable {M : Matrix (Fin n) (Fin n) R} {l : List (Fin n × Fin n)}
  {f : List (Fin n)} {x : ExteriorAlgebra R (ExtSpace R n)}

theorem extRun_invariant (p : ExtRun M l f x) :
    x = extPaired (extRowDual R) (extCoDual R) f (extEntries M l) := by
  induction p with
  | unit => simp [extEntries, extPaired]
  | entry i j => simp [extEntries, extPaired]
  | forget i _ ih => rw [ih, extPaired_append]; rfl
  | join _ _ hk hl ih jh => rw [ih, jh, extJoin M hk hl]

theorem extRun_complete (p : ExtRun M l f x)
    (hl : l.Perm (extIndices n)) (hf : f.Perm (List.finRange n)) :
    algebraMapInv x = M.det := by
  rw [extRun_invariant p, extEntries_perm M hl, exteriorPairedDeterminant M f hf]

/-- Initial processing of a list, before any early forgetting. -/
theorem extRun_entries (M : Matrix (Fin n) (Fin n) R) (k : List (Fin n × Fin n)) :
    ExtRun M k [] (extEntries M k) := by
  induction k with
  | nil => exact ExtRun.unit
  | cons e k ih =>
    obtain ⟨i, j⟩ := e
    rw [extEntries, List.map_cons, List.prod_cons]
    exact ExtRun.join (ExtRun.entry i j) ih (by simp [extAway]) (by simp [extAway])

theorem extRun_finish (p : ExtRun M l f x) (k : List (Fin n)) :
    ExtRun M l (f ++ k) (extPaired (extRowDual R) (extCoDual R) k x) := by
  induction k generalizing f x with
  | nil => simpa [extPaired] using p
  | cons i k ih =>
    have h := ih (ExtRun.forget i p)
    rw [List.append_assoc, List.singleton_append] at h
    exact h

theorem extRun_exists (A : Matrix (Fin n) (Fin n) R) :
    ∃ y, ExtRun A (extIndices n) (List.finRange n) y ∧ algebraMapInv y = A.det := by
  have p := extRun_finish (extRun_entries A (extIndices n)) (List.finRange n)
  rw [List.nil_append] at p
  exact ⟨_, p, extRun_complete p (.refl _) (.refl _)⟩

theorem extEntries_filter (M : Matrix (Fin n) (Fin n) R) (keep : Fin n × Fin n → Bool)
    (h : ∀ e, keep e = false → M e.1 e.2 = 0) (k : List (Fin n × Fin n)) :
    extEntries M (k.filter keep) = extEntries M k := by
  induction k with
  | nil => rfl
  | cons e k ih =>
    unfold extEntries at ih ⊢
    cases he : keep e with
    | false => simp only [List.filter_cons, he, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.prod_cons, h e he, zero_smul, add_zero, one_mul, ih]
    | true => simp only [List.filter_cons, he, ↓reduceIte, List.map_cons, List.prod_cons, ih]

/-- The support may include any chosen zero entries, for instance all potential diagonals. -/
theorem extRun_sparse (p : ExtRun M l f x) (keep : Fin n × Fin n → Bool)
    (h : ∀ e, keep e = false → M e.1 e.2 = 0)
    (hl : l.Perm ((extIndices n).filter keep)) (hf : f.Perm (List.finRange n)) :
    algebraMapInv x = M.det := by
  rw [extRun_invariant p, extEntries_perm M hl, extEntries_filter M keep h,
    exteriorPairedDeterminant M f hf]

variable {K : Type*} [Field K] [Fintype K]

/-- The scalar readout on each actual assignment. -/
theorem extFermat (z : K) [Decidable (z = 1)] :
    1 - (z - 1) ^ (Fintype.card K - 1) = if z = 1 then 1 else 0 := by
  split
  · rename_i hz
    rw [hz, sub_self, zero_pow (Nat.sub_pos_of_lt Fintype.one_lt_card).ne', sub_zero]
  · rename_i hz
    rw [FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr hz), sub_self]

theorem extRun_readout {A : Matrix (Fin n) (Fin n) K}
    {y : ExteriorAlgebra K (ExtSpace K n)} (p : ExtRun A l f y)
    (hl : l.Perm (extIndices n)) (hf : f.Perm (List.finRange n)) :
    1 - (algebraMapInv y - 1) ^ (Fintype.card K - 1) ≠ 0 ↔ A.det = 1 := by
  classical
  rw [extRun_complete p hl hf, extFermat]
  split <;> simp_all only [ne_eq, not_false_eq_true, one_ne_zero, not_true_eq_false]

end GraphMatroidUltimate
