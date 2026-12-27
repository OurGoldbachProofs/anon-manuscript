import Mathlib
import DiagonalRamseyBookDescent.DrbDiagonal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

variable {g : SmallColor} {k l t n m e : ℕ} {X Y : Finset ℕ} {p q δ : ℝ}

def rowFloor (g : SmallColor) (X Y : Finset ℕ) (p : ℝ) : Prop :=
  ∀ i ∈ X, p * Y.card ≤ ((smallNbr g true Y i).card:ℝ)

theorem trimRows (g : SmallColor) (X : Finset ℕ) (hp : 0 ≤ p)
    (hx : 0 < X.card) (he : q*(X.card:ℝ)^2 ≤ redCount g X) :
    ∃ T ⊆ X, rowFloor g T X p ∧ (q-p)*X.card ≤ (T.card:ℝ) := by
  classical
  let good := fun i => p * X.card ≤ ((smallNbr g true X i).card:ℝ)
  let T := X.filter good
  refine ⟨T,Finset.filter_subset _ _,fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  have lim : redCount g X ≤ ∑ i ∈ X, ((if good i then 1 else 0:ℝ)+p)*X.card := by
    apply Finset.sum_le_sum
    intro i _
    split
    next _ =>
      have hc : (((smallNbr g true X i).card):ℝ) ≤ X.card :=
        by exact_mod_cast Finset.card_le_card (smallNbrSub ..)
      linarith only [hc,mul_nonneg hp (Nat.cast_nonneg (α := ℝ) X.card)]
    next h => rw [zero_add]; exact (lt_of_not_ge h).le
  rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_boole,
    Finset.sum_const,nsmul_eq_mul] at lim
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<X.card by exact_mod_cast hx)
  unfold T
  linarith only [lim,he]

theorem blueOrDense (g : SmallColor) (X : Finset ℕ) (q : ℝ) :
    q*(X.card:ℝ)^2 ≤ redCount g X ∨
    ∃ i ∈ X, (1-q)*X.card-1 < ((smallNbr g false X i).card:ℝ) := by
  by_cases h : ∃ i ∈ X, (1-q)*X.card-1 < ((smallNbr g false X i).card:ℝ)
  · exact .inr h
  push Not at h
  left
  have v : ∀ i ∈ X, q * X.card ≤ ((smallNbr g true X i).card:ℝ) := by
    intro i hi
    have z : ((smallNbr g true X i).card:ℝ) + (smallNbr g false X i).card + 1 = X.card :=
      by exact_mod_cast smallNbrSum g hi
    linarith only [z,h i hi]
  have b := Finset.sum_le_sum v
  rw [Finset.sum_const,nsmul_eq_mul] at b
  unfold redCount
  linarith only [b]

theorem uniformRows (m n : ℕ) (hr : rowFloor g X Y (p+δ)) (hd : 0 < δ) :
    (X.card:ℝ)*(δ*Y.card)^(m+1) ≤ score n m g p X Y 1 := by
  let f := row n (centered (edgeOf g true) p) Y 1
  have v : ∀ i ∈ X, δ*Y.card ≤ f i := by
    intro i hi
    simp only [f,row,centered,Pi.one_apply,one_pow,one_mul,Finset.sum_sub_distrib,
      Finset.sum_boole,Finset.sum_const,nsmul_eq_mul,nbrEq]
    linarith only [hr i hi]
  apply sumEnergyLower m X f (by positivity)
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum v

theorem retainedCost {K : ℝ} (deg : m+1 = (n+1)*(e+1))
    (b : budget n m e g p X Y K) (hy : 0 < Y.card)
    (hr : rowFloor g X Y (p+δ)) (hd : 0 < δ) :
    δ^(m+1)*X.card*(Y.card:ℝ)^(e+1) ≤ K := by
  have u := b 1 zero_le_one
  simp only [mass,Pi.one_apply,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at u
  have a := (uniformRows m n hr hd).trans u
  have id1 : m+1 = n*(e+1)+(e+1) := by nlinarith
  rw [mul_pow, show (Y.card:ℝ)^(m+1) = (Y.card:ℝ)^(n*(e+1))*(Y.card:ℝ)^(e+1) by
    rw [← pow_add,id1]] at a
  apply le_of_mul_le_mul_left _ (show 0 < (Y.card:ℝ)^(n*(e+1)) by positivity)
  linarith only [a]

theorem retainedRestrict (h : rowFloor g X Y p) {T : Finset ℕ} (ht : T ⊆ X) :
    rowFloor g T Y p := fun i hi => h i (ht hi)

theorem extractionFailure (q : ℝ) (hq : 0 < q) (h1 : q < 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < q ∧ q < b ∧ b ≤ 1 ∧ (a+b)/2 = q := by
  let e := min q (1-q)
  have he : 0 < e := lt_min hq (by linarith)
  have h2 : e ≤ q := min_le_left _ _
  have h3 : e ≤ 1-q := min_le_right _ _
  exact ⟨q-e,q+e,by linarith,by linarith,by linarith,by linarith,by ring⟩

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.trimRows
#print axioms DiagonalRamseyBookDescent.blueOrDense
#print axioms DiagonalRamseyBookDescent.uniformRows
#print axioms DiagonalRamseyBookDescent.retainedCost
#print axioms DiagonalRamseyBookDescent.retainedRestrict
#print axioms DiagonalRamseyBookDescent.extractionFailure
