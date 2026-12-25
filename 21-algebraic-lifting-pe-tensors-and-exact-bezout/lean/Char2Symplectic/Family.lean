import Char2Symplectic.FrobeniusChart

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Frobenius
open Transfer (substDegree principal)
open Matrix MvPolynomial Universal.Frequency
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

structure Family (ι K : Type) [Field K] (D : ℕ) where
  M : Matrix ι ι (MvPolynomial ι K)
  symm : Mᵀ = M
  diag : ∀ i, M i i = X i
  deg : ∀ i j, i ≠ j → (M i j).totalDegree ≤ D

  p : ℕ
  charP : CharP K p
  powered : ∀ i j, i ≠ j → ∃ f : MvPolynomial ι K,
    M i j = bind₁ (fun k => X k ^ p) f

namespace Family
variable {D : ℕ} (A : Family ι K D)

def val (x : ι → K) := (eval x).mapMatrix A.M

theorem symmetric (x : ι → K) : (A.val x)ᵀ = A.val x := congrArg (eval x).mapMatrix A.symm

@[simp] theorem diagonal (x : ι → K) (j : ι) : A.val x j j = x j := by
  simp [val, A.diag]

def pivot (P : Finset ι) (x : ι → K) := (A.val x).submatrix (Subtype.val : ↥P → ι) (Subtype.val : ↥P → ι)

def BasisAt (P : Finset ι) (x : ι → K) :=
  P.card = (A.val x).rank ∧ (A.pivot P x).det ≠ 0

abbrev Free (P : Finset ι) := ↥(Pᶜ : Finset ι)

def freeze (P : Finset ι) (y : ↥P → K) (i : ι) : MvPolynomial (Free P) K :=
  if h : i ∈ P then C (y ⟨i,h⟩) else X ⟨i,Finset.mem_compl.mpr h⟩

def tail (P : Finset ι) (x : ι → K) (i : Free P) := x i

theorem specialize (P : Finset ι) (y : ↥P → K) (x : ι → K)
    (hx : ∀ i : ↥P, x i = y i) (p : MvPolynomial ι K) :
    eval (tail P x) (bind₁ (freeze P y) p) = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add _ _ ha hb => simp [ha,hb]
  | mul_X p i ih =>
    simp only [map_mul, ih, bind₁_X_right, eval_X, freeze]
    split
    · next h => rw [eval_C, ← hx ⟨i,h⟩]
    · rw [eval_X]; rfl


def Covered (P : Finset ι) (x : ι → K) := ∃ Q ⊆ P, A.BasisAt Q x
end Family
end Char2Symplectic.Frobenius
