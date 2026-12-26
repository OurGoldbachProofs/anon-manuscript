import GraphMatroidZenithCore.LatinExtreme

/-! Keep both exceptional exponents free, with the first exceptional column set to one.
The matching interchange identifies the actual coefficients before and after translation. -/

noncomputable section
namespace GraphMatroidZenith
open Finset Matrix MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sliceDegree (p h : ℕ) (a i : ι) : ℕ := if i = a then h else p-1

def sliceTarget (p h t : ℕ) (a b d : ι) :=
  latinIndexOf (Sum.elim (sliceDegree p h a) (fun j => if j = b then 0 else sliceDegree p t d j))

def sliceRows (p h : ℕ) (a : ι) (A : LatinBoard ι) :=
  ∏ i, latinBin (latinHere (latinDeg A i) i a) (sliceDegree p h a i) 1 1

def sliceCols (p t : ℕ) (b d : ι) (B : LatinBoard ι) :=
  ∏ j, latinBin (latinHere (latinCol B j) j b) (if j = b then 0 else sliceDegree p t d j)
    (if j = b then 0 else 1) (if j = b then 0 else -1)

def sliceWeight (p h t : ℕ) (a b d : ι) (x : LatinTriple ι) : ℤ :=
  (latinMatrix ℤ x.1).adjugate d a * (latinMatrix ℤ x.2.1).adjugate b a *
    (sliceRows p h a x.1 * sliceCols p t b d x.2.1)

theorem sliceEdgeCoeff (p h t : ℕ) (a b d : ι) (U V : LatinBoard ι) :
    (latinEdgeProd 1 b U V).coeff (sliceTarget p h t a b d) =
    (∏ i, latinBin (latinDeg U i) (sliceDegree p h a i) 1 1) *
    ∏ j, latinBin (latinCol V j) (if j = b then 0 else sliceDegree p t d j)
      (if j = b then 0 else 1) (if j = b then 0 else -1) := by
  let N := Sum.elim (latinDeg U) (latinCol V)
  let m := Sum.elim (sliceDegree p h a) (fun j => if j = b then 0 else sliceDegree p t d j)
  let u := Sum.elim (fun _ : ι => (1 : ℤ)) (fun j => if j = b then 0 else 1)
  let v := Sum.elim (fun _ : ι => (1 : ℤ)) (fun j => if j = b then 0 else -1)
  have he := latinAffine N m u v
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type] at he
  have hg (j : ι) : C (u (Sum.inr j)) * X (Sum.inr j) + C (v (Sum.inr j)) = latinRy 1 b j := by
    by_cases hj : j = b <;> simp [u,v,hj,latinRy,sub_eq_add_neg]
  simp_rw [hg] at he
  simpa only [N,m,u,v,Sum.elim_inl,Sum.elim_inr,map_one,one_mul,latinEdgeProd,
    latinRx,sliceTarget] using! he

def sliceTerm (p h t : ℕ) (a b d : ι) (x : LatinTriple ι)
    (σ τ : Equiv.Perm ι) : ℤ :=
  if latinHole a σ ≤ x.1 ∧ latinHole a τ ≤ x.2.1 then
    latinSign a d σ * latinSign a b τ *
      (latinEdgeProd 1 b (x.1-latinHole a σ) (x.2.1-latinHole a τ)).coeff (sliceTarget p h t a b d)
  else 0

theorem sliceExpand (p h t : ℕ) (a b d : ι) {x : LatinTriple ι}
    (hx : x ∈ latinAll ι) :
    sliceWeight p h t a b d x = ∑ σ, ∑ τ, sliceTerm p h t a b d x σ τ := by
  have hs := latinTriple_small ((latinAll_mem _).mp hx)
  have hA : ∀ e, x.1 e ≤ 1 := fun e => by specialize hs e; omega
  have hB : ∀ e, x.2.1 e ≤ 1 := fun e => by specialize hs e; omega
  rw [sliceWeight,latinHole_adj hA,latinHole_adj hB,Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro σ _
  rw [Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro τ _
  unfold sliceTerm
  by_cases hσ : latinHole a σ ≤ x.1
  · by_cases hτ : latinHole a τ ≤ x.2.1
    · by_cases ht : τ b = a
      · simp only [hσ,hτ,and_self,↓reduceIte,sliceEdgeCoeff,latinHole_row hσ,
          latinHole_col hτ ht,sliceRows,sliceCols]
      · simp [latinSign,ht]
    · simp [hτ]
  · simp [hσ]

/-- The unshifted coefficient, directly in terms of the two missing-edge matchings. -/
def latinChartTerm (p h t : ℕ) (a b d : ι) (C : LatinBoard ι) :=
  ∑ σ, ∑ τ, latinSign a b σ * latinSign a d τ *
    (∑ x ∈ latinSlice (latinHole a σ) (latinHole a τ) C,
      latinEdgeProd 0 b (x.1-latinHole a σ) (x.2.1-latinHole a τ)).coeff (sliceTarget p h t a b d)

theorem latinChart_swap (p h t : ℕ) (a b d : ι) (C : LatinBoard ι) :
    latinChartTerm p h t a b d C =
    ∑ x ∈ latinAll ι with x.2.2 = C, sliceWeight p h t a b d x := by
  calc
    _ = ∑ σ, ∑ τ, ∑ x ∈ latinAll ι with x.2.2 = C, sliceTerm p h t a b d x τ σ := by
      unfold latinChartTerm
      refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
      rw [latinSlice_swap, mul_comm (latinSign a b σ),coeff_sum,Finset.mul_sum]
      unfold sliceTerm
      rw [← sum_filter,filter_filter]
      rfl
    _ = _ := by
      rw [sum_comm]
      symm
      calc
        _ = ∑ x ∈ latinAll ι with x.2.2 = C, ∑ τ, ∑ σ, sliceTerm p h t a b d x τ σ :=
          sum_congr rfl (fun _ hx => sliceExpand _ _ _ _ _ _ (mem_filter.mp hx).1)
        _ = _ := by rw [sum_comm]; exact sum_congr rfl (fun _ _ => sum_comm)

end GraphMatroidZenith
