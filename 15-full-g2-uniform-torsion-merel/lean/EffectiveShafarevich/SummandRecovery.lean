import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveShafarevich.SummandRecovery

/-! Reconstruct actual direct factors from a finite box of rational
multiplicities, a list for each isogeny class, and an integral product test. -/
variable {A I : Type*}

def SemisimpleDecomposition (rank : A → I → ℕ) (prodA : A → A → A)
    (realize : (I → ℕ) → A) (related : A → A → Prop) : Prop :=
  (∀ a c i, rank (prodA a c) i = rank a i + rank c i) ∧
  (∀ a, related (realize (rank a)) a)

def Factor (prodA : A → A → A) (b a : A) : Prop :=
  ∃ c, prodA a c = b

def box [Fintype I] [DecidableEq I] (n : I → ℕ) : Finset (I → ℕ) :=
  Fintype.piFinset (fun i => Finset.range (n i + 1))

def pool [Fintype I] [DecidableEq I] [DecidableEq A] (rank : A → I → ℕ) (realize : (I → ℕ) → A)
    (classes : A → Finset A) (b : A) : Finset A :=
  (box (rank b)).biUnion fun m => classes (realize m)

def factors [DecidableEq A] (prodA : A → A → A) (b : A) (s : Finset A) : Finset A :=
  s.filter fun a => ∃ c ∈ s, prodA a c = b

theorem contained [Fintype I] [DecidableEq I] [DecidableEq A] {rank : A → I → ℕ}
    {prodA : A → A → A} {realize : (I → ℕ) → A} {related : A → A → Prop}
    {classes : A → Finset A} (semi : SemisimpleDecomposition rank prodA realize related)
    (cover : ∀ a b, related a b → b ∈ classes a) {b a : A}
    (le : ∀ i, rank a i ≤ rank b i) : a ∈ pool rank realize classes b := by
  refine Finset.mem_biUnion.mpr ⟨rank a, ?_, cover _ _ (semi.2 a)⟩
  exact Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le (le i))

theorem recover [Fintype I] [DecidableEq I] [DecidableEq A] {rank : A → I → ℕ}
    {prodA : A → A → A} {realize : (I → ℕ) → A} {related : A → A → Prop}
    {classes : A → Finset A} (semi : SemisimpleDecomposition rank prodA realize related)
    (cover : ∀ a b, related a b → b ∈ classes a) (b a : A) :
    a ∈ factors prodA b (pool rank realize classes b) ↔ Factor prodA b a := by
  rw [factors, Finset.mem_filter]
  constructor
  · rintro ⟨_,c,_,hc⟩
    exact ⟨c,hc⟩
  · rintro ⟨c,rfl⟩
    constructor
    · apply contained semi cover
      intro i
      rw [semi.1]
      exact Nat.le_add_right _ _
    · refine ⟨c,contained semi cover ?_,rfl⟩
      intro i
      rw [semi.1]
      exact Nat.le_add_left _ _

theorem count_pool [Fintype I] [DecidableEq I] [DecidableEq A] (rank : A → I → ℕ) (realize : (I → ℕ) → A)
    (classes : A → Finset A) (b : A) (n : ℕ)
    (hn : ∀ m ∈ box (rank b), (classes (realize m)).card ≤ n) :
    (pool rank realize classes b).card ≤ (box (rank b)).card * n :=
  Finset.card_biUnion_le_card_mul _ _ _ hn

theorem eighth_root {rank : A → I → ℕ} {product : A → A}
    (mult : ∀ a i, rank (product a) i = 8 * rank a i)
    {a b : A} (h : product a = b) (i : I) :
    8 ∣ rank b i ∧ rank b i / 8 = rank a i := by
  rw [← h, mult]
  omega

def projector (n : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, n; 0, 0]

theorem infinitely_many_projectors : Function.Injective projector ∧
    ∀ n, projector n * projector n = projector n := by
  constructor
  · intro x y h
    exact congrArg (fun a : Matrix (Fin 2) (Fin 2) ℤ => a 0 1) h
  · intro n
    ext i j
    fin_cases i <;> fin_cases j <;> simp [projector, Matrix.mul_apply, Fin.sum_univ_succ]

end EffectiveShafarevich.SummandRecovery

#print axioms EffectiveShafarevich.SummandRecovery.contained
#print axioms EffectiveShafarevich.SummandRecovery.recover
#print axioms EffectiveShafarevich.SummandRecovery.count_pool
#print axioms EffectiveShafarevich.SummandRecovery.eighth_root
#print axioms EffectiveShafarevich.SummandRecovery.infinitely_many_projectors
