import GraphMatroidZenithCore.LatinEdges

/-! Expand a cofactor as a signed sum over matchings that omit one row. -/

noncomputable section
namespace GraphMatroidZenith
open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def latinHole (a : ι) (σ : Equiv.Perm ι) : LatinBoard ι :=
  Finsupp.equivFunOnFinite.symm fun e => if e.1 ≠ a ∧ σ e.2 = e.1 then 1 else 0

theorem latinHole_apply (a : ι) (σ : Equiv.Perm ι) (i j : ι) :
    latinHole a σ (i,j) = if i ≠ a ∧ σ j = i then 1 else 0 := by
  simp [latinHole]

theorem latinHole_le (D : LatinBoard ι) (a : ι) (σ : Equiv.Perm ι) :
    latinHole a σ ≤ D ↔ ∀ j, σ j ≠ a → 1 ≤ D (σ j,j) := by
  constructor
  · intro h j hj
    simpa [latinHole_apply,hj] using h (σ j,j)
  · rintro h ⟨i,j⟩
    rw [latinHole_apply]
    split
    next he => obtain ⟨hi,rfl⟩ := he; exact h j hi
    next => omega

theorem latinHole_row {A : LatinBoard ι} {a : ι} {σ : Equiv.Perm ι} (hl : latinHole a σ ≤ A)
    (i : ι) : latinDeg (A - latinHole a σ) i = latinHere (latinDeg A i) i a := by
  unfold latinDeg latinHere
  simp only [Finsupp.tsub_apply]
  rw [sum_tsub_distrib _ (fun j _ => hl (i,j))]
  by_cases h : i = a <;> simp [latinHole_apply, h, ← Equiv.eq_symm_apply]

theorem latinHole_col {A : LatinBoard ι} {a b : ι} {σ : Equiv.Perm ι}
    (hl : latinHole a σ ≤ A) (hs : σ b = a)
    (j : ι) : latinCol (A - latinHole a σ) j = latinHere (latinCol A j) j b := by
  unfold latinCol latinHere
  simp only [Finsupp.tsub_apply]
  rw [sum_tsub_distrib _ (fun i _ => hl (i,j))]
  have h : ∀ i, latinHole a σ (i,j) = if σ j = i then (if j = b then 0 else 1) else 0 := by
    intro i
    by_cases hi : σ j = i
    · subst i
      by_cases hj : j = b <;> simp [latinHole_apply,← hs,hj]
    · simp [latinHole_apply,hi]
  simp_rw [h]
  by_cases hj : j = b <;> simp [hj]

def latinSign (a b : ι) (σ : Equiv.Perm ι) : ℤ :=
  if σ b = a then σ.sign else 0

theorem latinHole_term {A : LatinBoard ι} (hA : ∀ e, A e ≤ 1)
    (a b : ι) (σ : Equiv.Perm ι) :
    (σ.sign : ℤ) * (∏ j, ((latinMatrix ℤ A).updateRow a (Pi.single b 1)) (σ j) j) =
      if latinHole a σ ≤ A then latinSign a b σ else 0 := by
  by_cases hs : σ b = a
  · rw [latinSign,ite_eq_left hs]
    by_cases hl : latinHole a σ ≤ A
    · rw [ite_eq_left hl,prod_eq_one,mul_one]
      intro j _
      by_cases hj : j = b
      · simp [hj,hs]
      · have hn : σ j ≠ a := by simp [← hs,hj]
        have ht := le_antisymm (hA _) ((latinHole_le A a σ).mp hl j hn)
        simp [updateRow_apply,hn,latinMatrix,ht]
    · rw [ite_eq_right hl]
      rw [latinHole_le] at hl
      push Not at hl
      obtain ⟨j,hj,h0⟩ := hl
      apply mul_eq_zero_of_right
      apply prod_eq_zero (mem_univ j)
      simp [updateRow_apply,hj,latinMatrix,show A (σ j,j) = 0 by omega]
  · simp only [latinSign, ite_eq_right hs,ite_self]
    apply mul_eq_zero_of_right
    apply prod_eq_zero (mem_univ (σ.symm a))
    have ht : σ.symm a ≠ b := by intro h; exact hs (by rw [← h]; simp)
    simp [ht]

theorem latinHole_adj {A : LatinBoard ι} (hA : ∀ e, A e ≤ 1) (a b : ι) :
    (latinMatrix ℤ A).adjugate b a =
      ∑ σ : Equiv.Perm ι, if latinHole a σ ≤ A then latinSign a b σ else 0 := by
  rw [adjugate_apply,det_apply']
  simp only [Int.cast_id]
  exact sum_congr rfl (fun σ _ => latinHole_term hA a b σ)

end GraphMatroidZenith
