import AlgebraicLifting.OddTensor.ReducedColumns

/-! # Eliminating the column factor even without position symmetry -/
noncomputable section
namespace AlgebraicLifting.OddTensor
open Matrix MvPolynomial Submodule
variable {A B K S : Type} [Field K] [Fintype A] [Fintype B] [DecidableEq A]
    {D m p r : ℕ}

theorem chartAlternative (M : Matrix A B K) (s : Finset A) (h : RowBasis M s)
    (c : ↥s → B) :
    span K (Set.range (M.col ∘ c)) = span K (Set.range M.col) ∨
    let U := M.transpose.submatrix c Subtype.val
    U.det = 0 ∧ ∀ j, U.cramer (fun i => -M j (c i)) = 0 := by
  let U := M.transpose.submatrix c (Subtype.val : ↥s → A)
  by_cases hn : U.det = 0
  · right
    refine ⟨hn,fun j => ?_⟩
    have hm : M.row j ∈ span K (Set.range (M.row ∘ (Subtype.val : ↥s → A))) := by
      rw [h.2]; exact subset_span (Set.mem_range_self _)
    obtain ⟨v,hv⟩ := (mem_span_range_iff_exists_fun K).mp hm
    have he : (fun i => -M j (c i)) = -(U *ᵥ v) := by
      funext i
      simp only [Pi.neg_apply]
      congr 1
      rw [mulVec,dotProduct]
      simpa [Finset.sum_apply,U,mul_comm] using (congrFun hv (c i)).symm
    rw [he,map_neg,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,hn]
    simp
  left
  let P := M.submatrix id c
  refine Submodule.eq_of_le_of_finrank_eq (span_mono (Set.range_comp_subset_range _ _)) ?_
  change Module.finrank K (span K (Set.range P.col)) = _
  rw [← rank_eq_finrank_span_cols, ← rank_eq_finrank_span_cols M]
  have hl := rank_submatrix_le P.transpose id (Subtype.val : ↥s → A)
  rw [rank_transpose,rank_of_isUnit _ (by rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]; exact hn),
    Fintype.card_coe,← h.1] at hl
  exact le_antisymm (rank_submatrix_le _ _ _) hl

variable [Fintype S] [CharP K p]

/-- All singular column choices have zero Cramer numerators. Consequently all
the chart equations vanish simultaneously, and one can select a different
nonsingular Jacobian at each point. -/
theorem mergedFiber (M : Matrix A B (MvPolynomial A K)) (hD : ∀ i j, (M i j).totalDegree ≤ D)
    (hm : p ∣ m) (hp : 0 < m) (s : Finset A) (w : ↥s → K)
    (t : S → A → K) (ht : Function.Injective t) (hw : ∀ a i, t a i.val = w i)
    (hl : ∀ a, DiagLaw (atPoint M (t a)) (t a) m)
    (he : ∀ a, RowBasis (atPoint M (t a)) s) :
    Fintype.card S ≤ (1 + m * (s.card * D)) ^ (Fintype.card A - s.card) := by
  refine fixedMenu M hD hm hp s id w t ht hw hl ?_ (fun a c => chartAlternative _ _ (he a) c)
  intro a
  obtain ⟨c,hc,_⟩ := minorOnRows _ s (he a)
  exact ⟨c,hc⟩

def rowCost (n q m D s : ℕ) :=
  n.choose s * (q ^ s * (1 + m * (s * D)) ^ (n-s))

theorem mergedExact (M : Matrix A B (MvPolynomial A K)) (hD : ∀ i j, (M i j).totalDegree ≤ D)
    (hm : p ∣ m) (hp : 0 < m) (V : Finset K)
    (t : S → A → K) (ht : Function.Injective t) (hv : ∀ a i, t a i ∈ V)
    (hl : ∀ a, DiagLaw (atPoint M (t a)) (t a) m) (hr : ∀ a, (atPoint M (t a)).rank = r) :
    Fintype.card S ≤ rowCost (Fintype.card A) V.card m D r := by
  classical
  let L := (Finset.univ : Finset A).powersetCard r
  have get (a) : ∃ s : ↥L, RowBasis (atPoint M (t a)) s.val := by
    obtain ⟨s,h⟩ := chooseRows (atPoint M (t a))
    exact ⟨⟨s,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h.1.symm.trans (hr a)⟩⟩,h⟩
  choose s hs using get
  unfold rowCost
  rw [show (Fintype.card A).choose r = Fintype.card ↥L by simp [L]]
  apply countBy s
  intro u
  have he : u.val.card = r := (Finset.mem_powersetCard.mp u.property).2
  let f : {a // s a = u} → ↥u.val → ↥V := fun a j => ⟨t a.val j.val,hv _ _⟩
  rw [← he,show V.card ^ u.val.card = Fintype.card (↥u.val → ↥V) by simp]
  apply countBy f
  intro w
  refine mergedFiber M hD hm hp u.val (fun j => (w j).val)
    (fun a => t a.val.val) (ht.comp (Subtype.val_injective.comp Subtype.val_injective))
    (fun a j => congrArg Subtype.val (congrFun a.property j)) (fun a => hl _) ?_
  intro a
  have hh := hs a.val.val
  rw [a.val.property] at hh
  exact hh

theorem mergedBound (M : Matrix A B (MvPolynomial A K)) (hD : ∀ i j, (M i j).totalDegree ≤ D)
    (hm : p ∣ m) (hp : 0 < m) (V : Finset K)
    (t : S → A → K) (ht : Function.Injective t) (hv : ∀ a i, t a i ∈ V)
    (hl : ∀ a, DiagLaw (atPoint M (t a)) (t a) m) (hr : ∀ a, (atPoint M (t a)).rank ≤ r) :
    Fintype.card S ≤ ∑ i : Fin (r+1), rowCost (Fintype.card A) V.card m D i := by
  let f : S → Fin (r+1) := fun a => ⟨_,Nat.lt_succ_of_le (hr a)⟩
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  exact Finset.sum_le_sum fun i _ => mergedExact M hD hm hp V (t ∘ Subtype.val)
    (ht.comp Subtype.val_injective) (fun a => hv _) (fun a => hl _)
    (fun a => congrArg Fin.val a.property)

end AlgebraicLifting.OddTensor
