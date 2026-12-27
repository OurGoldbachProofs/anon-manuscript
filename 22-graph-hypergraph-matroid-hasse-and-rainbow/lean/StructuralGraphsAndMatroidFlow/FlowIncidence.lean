module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow

open Matrix Finset
variable {V E : Type*}

lemma columnCriterion (A : Matrix V E ℤ) (w : V → ℤ) (hw : ∀ x, w x ≠ 0)
    (ha : ∀ x e, A x e ∈ Set.range SignType.cast)
    (hp : ∀ e x y, x ≠ y → A x e ≠ 0 → A y e ≠ 0 →
      w x * A x e + w y * A y e = 0 ∧ ∀ z, z ≠ x → z ≠ y → A z e = 0) :
    A.IsTotallyUnimodular := by
  intro k f g hf hg
  induction k with
  | zero => use 1; simp
  | succ k ih =>
    by_cases h : ∃ j i, ∀ z, z ≠ i → A (f z) (g j) = 0
    · obtain ⟨j,i,h⟩ := h
      rw [det_succ_column _ j, Fintype.sum_eq_single i (fun z hz => by simp [h z hz])]
      change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
      refine mul_mem (mul_mem ?_ (ha _ _)) ?_
      · apply pow_mem
        exact ⟨-1, by simp⟩
      · exact ih _ _ (hf.comp Fin.succAbove_right_injective) (hg.comp Fin.succAbove_right_injective)
    push Not at h
    let B := A.submatrix f g
    have hn : (w ∘ f) ᵥ* B = 0 := by
      funext j
      obtain ⟨i, -, hi⟩ := h j 0
      obtain ⟨l, hl, hl'⟩ := h j i
      obtain ⟨hs, hz⟩ := hp _ _ _ (hf.ne hl) hl' hi
      change (∑ x, w (f x) * A (f x) (g j)) = 0
      rw [← sum_subset (subset_univ {l,i}) (by
        intro z _ nz
        simp only [mem_insert, mem_singleton, not_or] at nz
        rw [hz _ (hf.ne nz.1) (hf.ne nz.2), mul_zero]), sum_pair hl]
      exact hs
    have hz := congrArg (fun v => v ᵥ* B.adjugate) hn
    simp only [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, zero_vecMul] at hz
    have hz' : B.det * w (f 0) = 0 := congrFun hz 0
    exact ⟨0, by rw [SignType.coe_zero]; exact ((mul_eq_zero.mp hz').resolve_right (hw _)).symm⟩

variable [DecidableEq V]

def directedInc (s t : E → V) : Matrix V E ℤ :=
  of fun v e => (if v = s e then 1 else 0) - (if v = t e then 1 else 0)

def plainInc (s t : E → V) : Matrix V E ℤ :=
  of fun v e => (if v = s e then 1 else 0) + (if v = t e then 1 else 0)

theorem directedTU (s t : E → V) : (directedInc s t).IsTotallyUnimodular := by
  apply columnCriterion _ (fun _ => 1) (by simp)
  · intro x e
    simp only [directedInc, of_apply]
    split_ifs <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨-1, by norm_num⟩
  · intro e x y h
    simp only [directedInc, of_apply]
    grind

theorem bipartiteTU (s t : E → V) (c : V → Bool) (hc : ∀ e, c (s e) ≠ c (t e)) :
    (plainInc s t).IsTotallyUnimodular := by
  apply columnCriterion _ (fun x => if c x then 1 else -1) (by intro x; split <;> decide)
  · intro x e
    have h := hc e
    simp only [plainInc, of_apply]
    split_ifs <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | grind
  · intro e x y h
    have hn := hc e
    simp only [plainInc, of_apply]
    grind

theorem squareTU : (plainInc (id : Fin 4 → Fin 4) (· + 1)).IsTotallyUnimodular :=
  bipartiteTU _ _ (fun i => decide (i.val % 2 = 0)) (by decide)

theorem triangleDet : (plainInc (id : Fin 3 → Fin 3) (· + 1)).det = 2 := by
  rw [det_fin_three]
  decide

theorem triangleNotTU : ¬(plainInc (id : Fin 3 → Fin 3) (· + 1)).IsTotallyUnimodular := by
  intro h
  obtain ⟨s, hs⟩ := h 3 id id Function.injective_id Function.injective_id
  change (s : ℤ) = (plainInc (id : Fin 3 → Fin 3) (· + 1)).det at hs
  rw [triangleDet] at hs
  cases s <;> contradiction

theorem birkhoffVonNeumann {n R : Type*} [Fintype n] [DecidableEq n]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] {M : Matrix n n R}
    (hM : M ∈ doublyStochastic R n) :
    ∃ w : Equiv.Perm n → R, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧ ∑ σ, w σ • σ.permMatrix R = M :=
  exists_eq_sum_perm_of_mem_doublyStochastic hM

end StructuralGraphsAndMatroidFlow
