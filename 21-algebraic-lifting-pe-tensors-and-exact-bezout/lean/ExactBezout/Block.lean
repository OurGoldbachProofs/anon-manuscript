import ExactBezout.Selection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Universal.Frequency
open MvPolynomial
variable {ι K S : Type} [Field K] 
variable {κ : Type}

def secondWeight : ι ⊕ κ → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

def freezeFirst (x : ι → K) : MvPolynomial (ι ⊕ κ) K →ₐ[K] MvPolynomial κ K :=
  bind₁ (Sum.elim (fun i => C (x i)) X)

theorem freezeDegree (x : ι → K) (p : MvPolynomial (ι ⊕ κ) K) :
    (freezeFirst x p).totalDegree ≤ weightedTotalDegree secondWeight p := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  apply le_trans _ (le_weightedTotalDegree secondWeight he)
  rw [freezeFirst, bind₁_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  rw [Finsupp.weight_apply, Finsupp.sum]
  apply Finset.sum_le_sum
  intro j _
  apply (totalDegree_pow _ _).trans
  cases j <;> simp [secondWeight]

theorem evalFreeze (x : ι → K) (y : κ → K) (p : MvPolynomial (ι ⊕ κ) K) :
    eval y (freezeFirst x p) = eval (Sum.elim x y) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [freezeFirst]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => cases j <;> simp [freezeFirst] at hp ⊢ <;> simp [hp]

theorem derivFreeze [DecidableEq κ] [DecidableEq ι] (x : ι → K) (j : κ)
    (p : MvPolynomial (ι ⊕ κ) K) :
    pderiv j (freezeFirst x p) = freezeFirst x (pderiv (Sum.inr j) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [freezeFirst]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp]
    cases i <;> simp [freezeFirst, pderiv_X, Pi.single_apply, apply_ite]
    split <;> simp_all

variable [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] [Fintype S]

/-- The exact two-block coefficient for bidegrees (D,0), (*,E). No control of the
first-block degrees of the second group, even on its highest second-block terms. -/
theorem blockBezout (f : ι → MvPolynomial ι K) (g : κ → MvPolynomial (ι ⊕ κ) K)
    (D : ι → ℕ) (E : κ → ℕ) (hf : ∀ i, (f i).totalDegree ≤ D i)
    (hg : ∀ j, weightedTotalDegree secondWeight (g j) ≤ E j)
    (x : S → ι → K) (y : S → κ → K) (hxy : Function.Injective (fun s => (x s, y s)))
    (hx : ∀ s i, eval (x s) (f i) = 0) (hy : ∀ s j, eval (Sum.elim (x s) (y s)) (g j) = 0)
    (hA : ∀ s, (Matrix.of fun i j => eval (x s) (pderiv j (f i))).det ≠ 0)
    (hB : ∀ s, (Matrix.of fun i j => eval (Sum.elim (x s) (y s))
      (pderiv (Sum.inr j) (g i))).det ≠ 0) :
    Fintype.card S ≤ (∏ i, D i) * ∏ j, E j := by
  classical
  let T := SimpleZeros f
  have hfin := exactBezout f D hf
  let : Finite T := hfin.1
  let : Fintype T := Fintype.ofFinite T
  let a : S → T := fun s => ⟨x s, hx s, hA s⟩
  have hcard : Fintype.card T ≤ ∏ i, D i := by
    rw [← Nat.card_eq_fintype_card]
    exact hfin.2
  have bound (z : T) : Fintype.card {s // a s = z} ≤ ∏ j, E j := by
    have eq (s : {s // a s = z}) : x s.val = z.val := congrArg (fun t : T => t.val) s.property
    refine selectionBound (fun j (_ : Unit) => freezeFirst z.val (g j)) E
      (fun j _ => (freezeDegree _ _).trans (hg j)) (fun s => y s.val) ?_ ?_ ?_
    · intro s t h
      exact Subtype.ext (hxy (Prod.ext ((eq s).trans (eq t).symm) h))
    · intro s j _
      rw [evalFreeze, ← eq s]
      exact hy _ _
    intro s
    refine ⟨fun _ => (), ?_⟩
    simp only [derivFreeze, evalFreeze, ← eq s]
    exact hB _
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv a), Fintype.card_sigma]
  apply le_trans (Finset.sum_le_sum fun z _ => bound z)
  simpa using Nat.mul_le_mul_right (∏ j, E j) hcard

#print axioms blockBezout
end Universal.Frequency
