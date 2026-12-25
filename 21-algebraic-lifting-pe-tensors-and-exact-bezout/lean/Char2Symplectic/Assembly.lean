import Char2Symplectic.Occurrences

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.PosOneInThreeSat
open Matrix
variable {F V₀ I J : Type} [Field F]

abbrev Family (V₀ I F : Type) := (V₀ → F) → Matrix I I F

def coeff [DecidableEq V₀] (M : Family V₀ I F) (v : V₀) := M (Pi.single v 1) - M 0

section
variable [DecidableEq V₀] [Fintype V₀]

def Aff (f : (V₀ → F) → F) : Prop :=
  ∀ x, f x = f 0 + ∑ v, x v * (f (Pi.single v 1) - f 0)

theorem Aff.const (z : F) : Aff (V₀ := V₀) (fun _ => z) := by
  intro x
  simp

theorem Aff.proj (v : V₀) : Aff (F := F) (fun x => x v) := by
  intro x
  simp [Pi.single_apply]

theorem Aff.sub {f g : (V₀ → F) → F} (hf : Aff f) (hg : Aff g) :
    Aff (fun x => f x - g x) := by
  intro x
  have e v : x v * (f (Pi.single v 1) - g (Pi.single v 1) - (f 0 - g 0)) =
      x v * (f (Pi.single v 1) - f 0) - x v * (g (Pi.single v 1) - g 0) := by ring
  simp only [e, Finset.sum_sub_distrib]
  rw [hf x,hg x]
  ring

theorem Aff.weight {f : (V₀ → F) → F} (hf : Aff f) (a : F) :
    Aff (fun x => f x * a) := by
  intro x
  simp only [← sub_mul, ← mul_assoc, ← Finset.sum_mul, ← add_mul, ← hf x]

def Affine (M : Family V₀ I F) : Prop := ∀ i j, Aff fun x => M x i j

theorem expand {M : Family V₀ I F} (h : Affine M) (x : V₀ → F) :
    M 0 + ∑ v, x v • coeff M v = M x := by
  ext i j
  simpa only [coeff, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] using
    (h i j x).symm

end

def join (M : Family V₀ I F) (N : Family V₀ J F) : Family V₀ (I ⊕ J) F :=
  fun x => fromBlocks (M x) 0 0 (N x)

def Diag [DecidableEq V₀] (M : Family V₀ I F) : Prop := ∀ v i j, i ≠ j → coeff M v i j = 0

def Sym (M : Family V₀ I F) : Prop := ∀ x, (M x)ᵀ = M x

def Thin [DecidableEq V₀] (M : Family V₀ I F) (b : ℕ) : Prop :=
  ∀ v, ∃ s : Finset I, s.card ≤ b ∧ ∀ i, i ∉ s → ∀ j, coeff M v i j = 0

theorem Affine.joined [DecidableEq V₀] [Fintype V₀] {M : Family V₀ I F} {N : Family V₀ J F}
    (h : Affine M) (g : Affine N) : Affine (join M N) := by
  rintro (i|i) (j|j)
  · exact h i j
  · exact Aff.const 0
  · exact Aff.const 0
  · exact g i j

theorem Diag.joined [DecidableEq V₀] {M : Family V₀ I F} {N : Family V₀ J F}
    (h : Diag M) (g : Diag N) : Diag (join M N) := by
  rintro v (i|i) (j|j) hij
  · exact h v i j (fun he => hij (congrArg Sum.inl he))
  · simp [coeff,join]
  · simp [coeff,join]
  · exact g v i j (fun he => hij (congrArg Sum.inr he))

theorem Sym.joined {M : Family V₀ I F} {N : Family V₀ J F}
    (h : Sym M) (g : Sym N) : Sym (join M N) := by
  intro x
  simp [join,fromBlocks_transpose,h x,g x]

theorem Thin.joined [DecidableEq V₀] {M : Family V₀ I F} {N : Family V₀ J F} {a b : ℕ}
    (h : Thin M a) (g : Thin N b) : Thin (join M N) (a+b) := by
  classical
  intro v
  obtain ⟨s,hs,he⟩ := h v
  obtain ⟨t,ht,hf⟩ := g v
  refine ⟨s.disjSum t, by simpa using Nat.add_le_add hs ht, ?_⟩
  rintro (i|i) hi (j|j)
  · exact he i (by simpa using hi) j
  · simp [coeff,join]
  · simp [coeff,join]
  · exact hf i (by simpa using hi) j

theorem Thin.bound [DecidableEq V₀] [Fintype I] {M : Family V₀ I F} {a : ℕ}
    (h : Thin M a) (v : V₀) : (coeff M v).rank ≤ a := by
  obtain ⟨s,hs,he⟩ := h v
  refine le_trans (rank_le_card_of_support_subset _ s ?_) hs
  rw [Function.support_subset_iff']
  intro i hi
  exact funext (he i hi)

theorem joinGood [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Family V₀ I F) (N : Family V₀ J F) (x : V₀ → F) :
    (join M N x).det ≠ 0 ↔ (M x).det ≠ 0 ∧ (N x).det ≠ 0 := by
  simp [join,det_fromBlocks_zero₂₁]

variable {c : ℕ}

def tests (c : ℕ) (F : Type) [Field F] : Family (V c) (Fin 4 × Fin c) F :=
  fun x => blockDiagonal fun j => clause (x (0,j)) (x (1,j)) (x (2,j))

theorem testsGood (b : V c → Bool) :
    (tests c F (bit F ∘ b)).det ≠ 0 ↔ Valid b := by
  simp [tests,det_blockDiagonal,Finset.prod_ne_zero_iff,clauseTruth,Valid]

theorem testsAff : Affine (tests c F) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  by_cases e : j = l
  · subst l
    simp only [tests,blockDiagonal_apply_eq]
    fin_cases i <;> fin_cases k <;> simp [clause] <;>
      first | exact Aff.const _ | exact (Aff.const _).sub (Aff.proj _)
  · simp only [tests,blockDiagonal_apply_ne _ _ _ e]
    exact Aff.const _

theorem testsSym : Sym (tests c F) := by
  intro x
  rw [tests,blockDiagonal_transpose]
  congr 1
  funext j
  ext i k
  fin_cases i <;> fin_cases k <;> rfl

theorem testsDiag : Diag (tests c F) := by
  rintro v ⟨i,j⟩ ⟨k,l⟩ h
  by_cases e : j = l
  · subst l
    fin_cases i <;> fin_cases k <;> simp_all [coeff,tests,clause]
  · simp [coeff,tests,blockDiagonal_apply_ne _ _ _ e]

theorem testsThin : Thin (tests c F) 1 := by
  rintro ⟨a,b⟩
  refine ⟨{(a.succ,b)},by simp,?_⟩
  rintro ⟨i,j⟩ hi u
  by_cases e : (i,j) = u
  · subst u
    fin_cases a <;> fin_cases i <;>
      simp_all [coeff,tests,clause,Pi.single_apply,Ne.symm]
  exact testsDiag _ _ _ e

end Char2Symplectic.PosOneInThreeSat
