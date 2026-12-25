import AlgebraicLifting.Core.Selection

/-!
# Weighted Bézout without rounding

Pull back each coordinate along a separable cover of the required degree.
If the characteristic divides the degree, the linear term in the cover
makes its derivative a unit. Otherwise translate away the single branch
value. Only finitely many target values have to be avoided.
-/

noncomputable section
namespace AlgebraicLifting.Core
variable {ι K S : Type} [Field K]

open Polynomial in
theorem coverBranches [IsAlgClosed K] [DecidableEq K] {n : ℕ} (hn : 0 < n) (b : K) (hb : b ≠ 0) :
    let a : K := if (n : K) = 0 then 1 else 0
    ∃ u : Fin n ↪ K, ∀ i, (u i) ^ n + a * u i = b ∧
      (n : K) * (u i) ^ (n - 1) + a ≠ 0 := by
  classical
  intro a
  let f := (X ^ n + C a * X - C b : K[X])
  have hdeg : f.natDegree = n := by
    rw [show f = X ^ n + (C a * X - C b) by unfold f; ring]
    by_cases hc : (n : K) = 0
    · have h₁ : 1 < n := by
        have : n ≠ 1 := by rintro rfl; simp at hc
        omega
      rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
      rw [natDegree_X_pow]
      exact lt_of_le_of_lt (natDegree_sub_le _ _) (by simp [a,hc,h₁])
    · simp [a,hc,sub_eq_add_neg, ← map_neg]
  have hs : f.Separable := by
    by_cases hc : (n : K) = 0
    · rw [separable_def]
      simp [f, a, hc, derivative_X_pow]
      exact ⟨0,1,by simp⟩
    · simpa [f,a,hc] using separable_X_pow_sub_C b hc hb
  have hf : f ≠ 0 := by intro h; simp [h] at hdeg; omega
  have hc : Fintype.card ↥f.roots.toFinset = n := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hs),
      ← (IsAlgClosed.splits f).natDegree_eq_card_roots, hdeg]
  let e : Fin n ≃ ↥f.roots.toFinset := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hc])
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun i => ?_⟩
  have h := (mem_roots hf).mp (Multiset.mem_toFinset.mp (e i).property)
  change (e i).val ^ n + a * (e i).val = b ∧
    (n : K) * (e i).val ^ (n-1) + a ≠ 0
  have he : (e i).val ^ n + a * (e i).val = b := by
    simpa [IsRoot,f,sub_eq_zero] using h
  refine ⟨he, ?_⟩
  by_cases hn' : (n : K) = 0
  · simp [a,hn']
  have hu : (e i).val ≠ 0 := by
    intro hz
    simp [hz,zero_pow hn.ne',hb.symm] at he
  simp [a,hn',hu]

open MvPolynomial

theorem coverDegree (w : ι → ℕ) (g : ι → MvPolynomial ι K)
    (hg : ∀ i, (g i).totalDegree ≤ w i) (f : MvPolynomial ι K) :
    (bind₁ g f).totalDegree ≤ weightedTotalDegree w f := by
  conv_lhs => rw [f.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  apply le_trans _ (le_weightedTotalDegree w he)
  rw [bind₁_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  rw [Finsupp.weight_apply, Finsupp.sum]
  apply Finset.sum_le_sum
  intro j _
  exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg j))

theorem coverEval (g : ι → MvPolynomial ι K) (x : ι → K) (f : MvPolynomial ι K) :
    eval x (bind₁ g f) = eval (eval x ∘ g) f := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add _ _ ha hb => simp [ha,hb]
  | mul_X _ _ ih => simp [ih]


theorem coverJacobian (g : ι → MvPolynomial ι K) (j : ι) (a : MvPolynomial ι K)
    (hg : ∀ i, pderiv j (g i) = bind₁ g (pderiv j (X i)) * a)
    (f : MvPolynomial ι K) :
    pderiv j (bind₁ g f) = bind₁ g (pderiv j f) * a := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add _ _ ha hb => simp [ha,hb,add_mul]
  | mul_X _ i ih =>
    rw [map_mul, pderiv_mul, ih, bind₁_X_right, hg i, pderiv_mul, map_add, map_mul,
      map_mul, bind₁_X_right]
    ring

variable [DecidableEq ι] [Fintype ι]

/-- No divisibility constraint relating the degree of row i to weight i. -/
theorem unroundedFamily [Fintype S] (f : ι → MvPolynomial ι K)
    (w D : ι → ℕ) (hw : ∀ i, 0 < w i) (hd : ∀ i, weightedTotalDegree w (f i) ≤ D i)
    (x : S → ι → K) (hi : Function.Injective x) (hz : ∀ s i, eval (x s) (f i) = 0)
    (hj : ∀ s, (Matrix.of fun i j => eval (x s) (pderiv j (f i))).det ≠ 0) :
    Fintype.card S * (∏ i, w i) ≤ ∏ i, D i := by
  classical
  let L := AlgebraicClosure K
  let e := algebraMap K L
  choose c hc using fun i => Infinite.exists_notMem_finset
    (Finset.univ.image (fun s => e (x s i)))
  have hne (s) (i) : e (x s i) - c i ≠ 0 := sub_ne_zero.mpr (by
    intro h
    exact hc i (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, h⟩))
  let a (i) : L := if (w i : L) = 0 then 1 else 0
  let g (i : ι) : MvPolynomial ι L := X i ^ w i + C (a i) * X i + C (c i)
  let b (i : ι) : MvPolynomial ι L := (w i : MvPolynomial ι L) * X i ^ (w i - 1) + C (a i)
  have hg (i) : (g i).totalDegree ≤ w i := by
    apply (totalDegree_add _ _).trans
    refine max_le ((totalDegree_add _ _).trans ?_) (by simp)
    rw [totalDegree_X_pow]
    exact max_le le_rfl ((totalDegree_mul _ _).trans (by simpa using (show 1 ≤ w i from hw i)))
  have hg' (j i) : pderiv j (g i) = bind₁ g (pderiv j (X i)) * b j := by
    by_cases h : i = j
    · subst i
      simp [g,b]
    simp [g,pderiv_X,h]
  choose u hu using fun s i => coverBranches (hw i) _ (hne s i)
  let T := S × ((i : ι) → Fin (w i))
  let y (t : T) (i) := u t.1 i (t.2 i)
  have he (t : T) : eval (y t) ∘ g = e ∘ x t.1 := by
    funext i
    simp only [Function.comp_apply, g, map_add, map_mul, eval_C, eval_X, map_pow]
    exact (eq_sub_iff_add_eq.mp (hu t.1 i (t.2 i)).1)
  have hy : Function.Injective y := by
    rintro ⟨s,v⟩ ⟨t,z⟩ h
    have ht : e ∘ x s = e ∘ x t := by
      calc
        _ = eval (y (s,v)) ∘ g := (he _).symm
        _ = eval (y (t,z)) ∘ g := by rw [h]
        _ = _ := he _
    have hst : s = t := hi (funext fun i => e.injective (congrFun ht i))
    subst t
    exact Prod.ext rfl (funext fun i => (u s i).injective (congrFun h i))
  let F := fun i => bind₁ g (MvPolynomial.map e (f i))
  have hD (i) : (F i).totalDegree ≤ D i := by
    apply (coverDegree w g hg _).trans
    apply Finset.sup_le
    exact fun m hm => (le_weightedTotalDegree w (support_map_subset e (f i) hm)).trans (hd i)
  have hcard : Fintype.card T = Fintype.card S * ∏ i, w i := by simp [T,Fintype.card_pi]
  rw [← hcard]
  refine selectionBound (fun i (_ : Unit) => F i) D (fun i _ => hD i) y hy ?_ ?_
  · intro t i _
    rw [show F i = _ from rfl, coverEval, he, mapPoint, hz, map_zero]
  intro t
  refine ⟨fun _ => (), ?_⟩
  let J := Matrix.of fun i j => eval (x t.1) (pderiv j (f i))
  have eq : (Matrix.of fun i j => eval (y t) (pderiv j (F i))) =
      e.mapMatrix J * Matrix.diagonal (fun i => eval (y t) (b i)) := by
    ext i j
    simp only [F,J,Matrix.of_apply,coverJacobian g j _ (hg' j),pderiv_map,
      map_mul,coverEval,he,mapPoint,Matrix.mul_diagonal,RingHom.mapMatrix_apply,Matrix.map_apply]
  rw [eq,Matrix.det_mul,← RingHom.map_det,Matrix.det_diagonal]
  refine mul_ne_zero (by rw [← map_zero e]; exact e.injective.ne (hj _))
    (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
  simp only [b,map_add,map_mul,map_natCast,map_pow,eval_X,eval_C]
  exact (hu t.1 i (t.2 i)).2

theorem unroundedWeighted (f : ι → MvPolynomial ι K) (w D : ι → ℕ)
    (hw : ∀ i, 0 < w i) (hd : ∀ i, weightedTotalDegree w (f i) ≤ D i) :
    Finite (SimpleZeros f) ∧ Nat.card (SimpleZeros f) * (∏ i, w i) ≤ ∏ i, D i := by
  let h := (exactBezout f _ (fun _ => le_rfl)).1
  let _ := Fintype.ofFinite (SimpleZeros f)
  refine ⟨h, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact unroundedFamily f w D hw hd Subtype.val Subtype.val_injective
    (fun s => s.property.1) (fun s => s.property.2)

end AlgebraicLifting.Core
