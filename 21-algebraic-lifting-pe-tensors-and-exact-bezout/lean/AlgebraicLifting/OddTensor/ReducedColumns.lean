import AlgebraicLifting.OddTensor.Transitive

/-!
# Reduced column charts

After choosing a row basis, move its interpolation formulas to each tail
slot. Iteration keeps the column space unchanged on the smaller alphabet.
-/
noncomputable section
namespace AlgebraicLifting.OddTensor
open Matrix Finset Submodule
variable {A B K : Type} [Field K] {d : ℕ}

def RowBasis [Fintype B] (M : Matrix A B K) (s : Finset A) : Prop :=
  M.rank = s.card ∧ span K (Set.range (M.row ∘ (Subtype.val : ↥s → A))) =
    span K (Set.range M.row)

theorem tailSpan {T : (Fin (d+1) → A) → K} (h : SlotSymmetry T)
    [Fintype A] (s : Finset A) (hs : RowBasis (flat T) s) :
    let C : (Fin d → ↥s) → Fin d → A := fun b => Subtype.val ∘ b
    span K (Set.range ((flat T).col ∘ C)) = span K (Set.range (flat T).col) := by
  classical
  intro C
  refine le_antisymm (span_mono (Set.range_comp_subset_range _ _)) (span_le.mpr ?_)
  rintro _ ⟨b,rfl⟩
  let V := span K (Set.range ((flat T).col ∘ C))
  suffices ∀ p : Finset (Fin d), ∀ v : Fin d → A, (∀ j ∉ p, v j ∈ s) → (flat T).col v ∈ V from
    this univ b (by simp)
  intro p
  induction p using Finset.induction_on with
  | empty =>
    intro v hv
    exact subset_span ⟨fun j => ⟨v j,hv j (by simp)⟩,rfl⟩
  | @insert j p hj ih =>
    intro v hv
    have hm : (flat T).row (v j) ∈ span K (Set.range ((flat T).row ∘
        (Subtype.val : ↥s → A))) := by
      rw [hs.2]
      exact subset_span (Set.mem_range_self _)
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun K).mp hm
    have hc' (w : Fin d → A) : T (Fin.cons (v j) w) = ∑ i : ↥s, c i * T (Fin.cons i.val w) := by
      simpa [Finset.sum_apply,flat] using (congrFun hc w).symm
    have he : (flat T).col v =
        ∑ i : ↥s, c i • (flat T).col (Function.update v j i.val) := by
      ext x
      rw [Finset.sum_apply]
      refine (slotFormula h Subtype.val (v j) c hc' (Fin.cons x v) j.succ (by simp)).trans ?_
      refine sum_congr rfl fun i _ => ?_
      have eq : Function.update (Fin.cons (α := fun _ => A) x v) j.succ i.val =
          Fin.cons x (Function.update v j i.val) := by
        funext k
        cases k using Fin.cases <;> simp [Function.update_apply, Ne.symm (Fin.succ_ne_zero j)]
      rw [eq]
      rfl
    rw [he]
    refine V.sum_mem fun i _ => V.smul_mem _ (ih _ ?_)
    intro k hk
    by_cases hk' : k = j
    · simp [hk']
    rw [Function.update_of_ne hk']
    exact hv k (by simp [hk,hk'])

variable [Fintype A] [Fintype B]

theorem basisOfMinor [DecidableEq A] (M : Matrix A B K) (s : Finset A) (c : ↥s → B)
    (hr : s.card = M.rank) (hn : (M.transpose.submatrix c Subtype.val).det ≠ 0) :
    RowBasis M s := by
  refine ⟨hr.symm, Submodule.eq_of_le_of_finrank_eq
    (span_mono (Set.range_comp_subset_range _ _)) ?_⟩
  have h : (M.transpose.submatrix c (Subtype.val : ↥s → A)).rank = s.card := by
    rw [rank_of_isUnit _ (by rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact hn),
      Fintype.card_coe]
  let N := M.submatrix (Subtype.val : ↥s → A) id
  change Module.finrank K (span K (Set.range N.row)) = _
  rw [← rank_eq_finrank_span_row, ← rank_eq_finrank_span_row]
  refine le_antisymm (rank_submatrix_le M _ _) ?_
  rw [← hr, ← h, ← rank_transpose N]
  exact rank_submatrix_le N.transpose c id

theorem chooseRows [DecidableEq A] (M : Matrix A B K) : ∃ s, RowBasis M s := by
  obtain ⟨s,c,hr,hn,_⟩ := chooseMinor M
  exact ⟨s,basisOfMinor M s c hr hn⟩

theorem minorOnRows [DecidableEq A] (M : Matrix A B K) (s : Finset A)
    (hs : RowBasis M s) :
    ∃ c : ↥s → B, (M.transpose.submatrix c Subtype.val).det ≠ 0 ∧
      span K (Set.range (M.col ∘ c)) = span K (Set.range M.col) := by
  let N := M.submatrix (Subtype.val : ↥s → A) id
  have hr : N.rank = M.rank := by
    rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row M, ← hs.2]; rfl
  obtain ⟨κ,hκ,c,hc,hi,_⟩ := chooseColumns N
  let e : ↥s ≃ κ := Fintype.equivOfCardEq (by rw [hc,hr,hs.1,Fintype.card_coe])
  have hn : (M.transpose.submatrix (c ∘ e) Subtype.val).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,← linearIndependent_row_iff_isUnit]
    exact hi.comp _ e.injective
  refine ⟨_,hn,Submodule.eq_of_le_of_finrank_eq (span_mono (Set.range_comp_subset_range _ _)) ?_⟩
  let P := M.submatrix id (c ∘ e)
  change Module.finrank K (span K (Set.range P.col)) = _
  rw [← rank_eq_finrank_span_cols, ← rank_eq_finrank_span_cols M]
  refine le_antisymm (rank_submatrix_le _ _ _) ?_
  have hl := rank_submatrix_le P.transpose id (Subtype.val : ↥s → A)
  rw [rank_transpose,rank_of_isUnit _ (by rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact hn),
    Fintype.card_coe,← hs.1] at hl
  exact hl

theorem constantUnique {T U : (Fin (d+1) → A) → K} (hd : 0 < d) (h : SlotSymmetry T)
    (s : Finset A) (ht : RowBasis (flat T) s) (hu : RowBasis (flat U) s)
    (he : ∀ a, (∃ j, a j ∈ s) ∨ ¬Pure a → T a = U a) : T = U := by
  have hrows : (flat T).row ∘ (Subtype.val : ↥s → A) =
      (flat U).row ∘ (Subtype.val : ↥s → A) := by
    funext i b
    exact he (Fin.cons i.val b) (.inl ⟨0,by simp⟩)
  have hall (i : A) : (flat U).row i ∈ span K (Set.range (flat T).row) := by
    rw [← ht.2,hrows,hu.2]
    exact subset_span (Set.mem_range_self _)
  funext a
  let i := a 0
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun K).mp (hall i)
  have hh (b : Fin d → A) : ∑ j, c j * T (Fin.cons j b) = U (Fin.cons i b) := by
    simpa [Finset.sum_apply,flat] using congrFun hc b
  have htail (b : Fin d → ↥s) :
      T (Fin.cons i (Subtype.val ∘ b)) = U (Fin.cons i (Subtype.val ∘ b)) :=
    he _ (.inl ⟨(⟨0,hd⟩ : Fin d).succ,by rw [Fin.cons_succ]; exact (b _).property⟩)
  have hv : (flat T).col (Fin.tail a) ∈ span K (Set.range ((flat T).col ∘
      (fun b : Fin d → ↥s => Subtype.val ∘ b))) := by
    rw [tailSpan h s ht]
    exact subset_span (Set.mem_range_self _)
  have hlin : ∀ v ∈ span K (Set.range ((flat T).col ∘
      (fun b : Fin d → ↥s => Subtype.val ∘ b))), v i = c ⬝ᵥ v := by
    intro v hv'
    induction hv' using Submodule.span_induction with
    | mem v hv' =>
      obtain ⟨b,rfl⟩ := hv'
      exact (htail b).trans (hh _).symm
    | zero => simp
    | add x y _ _ hx hy => rw [Pi.add_apply,hx,hy,dotProduct_add]
    | smul r x _ hx => rw [Pi.smul_apply,hx,dotProduct_smul]
  have hfinal : T (Fin.cons i (Fin.tail a)) = U (Fin.cons i (Fin.tail a)) :=
    (hlin _ hv).trans (hh _)
  simpa only [i,Fin.cons_self_tail] using hfinal

end AlgebraicLifting.OddTensor
