import AlgebraicLifting.CharTwo.Schur

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.CharTwo.Transfer
open Matrix MvPolynomial AlgebraicLifting.CharTwo.Frequency
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

structure Family (ι K : Type) [Field K] (D : ℕ) where
  M : Matrix ι ι (MvPolynomial ι K)
  symm : Mᵀ = M
  diag : ∀ i, M i i = X i
  deg : ∀ i j, i ≠ j → (M i j).totalDegree ≤ D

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

variable [CharP K 2]
theorem exactFiber {S : Type} [Fintype S] (g : S → ι → K) (hg : Function.Injective g)
    (P : Finset ι) (y : ↥P → K) (hy : ∀ s, ∀ i : ↥P, g s i = y i)
    (hp : ∀ s, A.BasisAt P (g s)) (hd : 1 ≤ D) :
    Fintype.card S ≤ ((P.card+1)*D+1) ^ (Fintype.card ι - P.card) := by
  let F := bind₁ (freeze P y)
  let U := Matrix.of fun (i j : ↥P) => F (A.M i j)
  let b := fun (j : Free P) (i : ↥P) => F (A.M i j)
  have hu : Uᵀ = U := by
    apply Matrix.ext
    intro i j
    exact congrArg F (congrArg (fun M => M i.val j.val) A.symm)
  have hw (i : ↥P) : U i i = C (y i) := by
    simp [U,F,A.diag,freeze,i.property]
  have hdeg (i j : ι) : (F (A.M i j)).totalDegree ≤ D := by
    refine (substDegree _ ?_ _).trans ?_
    · intro k
      unfold freeze
      split <;> simp
    · by_cases h : i = j
      · subst j
        rwa [A.diag,totalDegree_X]
      · exact A.deg i j h
  have hs (s : S) :
      (∀ j, eval (tail P (g s)) (schur U b j) = 0) ∧
      (Matrix.of fun i j => eval (tail P (g s)) (pderiv j (schur U b i))).det ≠ 0 := by
    have he : (eval (tail P (g s))).mapMatrix U = A.pivot P (g s) := by
      ext i j
      exact specialize P y _ (hy s) _
    have hb (j : Free P) : eval (tail P (g s)) ∘ b j =
        fun i : ↥P => A.val (g s) i j := funext fun i => specialize P y _ (hy s) _
    refine schurSimple U b y hu hw _ (by rw [he]; exact (hp s).2) ?_
    intro j
    have hv : y = fun i : ↥P => A.val (g s) i i := funext fun i => by rw [A.diagonal,hy]
    rw [Chart.evalEquations, he, hb]
    have hc := Chart.cramerRelation (A.val (g s)) (Subtype.val : ↥P → ι)
      (A.symmetric _) (hp s).2 (by rw [Fintype.card_coe,(hp s).1]) j
    rw [hv]
    simp only [A.diagonal] at hc ⊢
    exact hc
  have hin : Function.Injective (tail P ∘ g) := by
    intro a b he
    apply hg
    funext i
    by_cases h : i ∈ P
    · exact (hy a ⟨i,h⟩).trans (hy b ⟨i,h⟩).symm
    · exact congrFun he (⟨i,Finset.mem_compl.mpr h⟩ : Free P)
  have hh := AlgebraicLifting.Core.smoothFamilyBound (schur U b) _ (schurDegree U b hd
    (fun i j => hdeg i j) (fun j i => hdeg i j)) _ hin (fun s => (hs s).1) (fun s => (hs s).2)
  simpa only [Free,Fintype.card_coe,Finset.card_compl] using hh

end Family
end AlgebraicLifting.CharTwo.Transfer
