import TensorRigidity.SwitchMatrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Switch

open Matrix

variable {R C D K I J : Type} [Field K]

theorem pivot_rank [Fintype R] [Fintype C] [Fintype D] [DecidableEq D]
    (M : Matrix R C K) (r : D → R) (c : D → C) (v : D → K) (hv : ∀ d, v d ≠ 0)
    (hp : ∀ d e, M (r d) (c e) = if d = e then v e else 0)
    (hs : ∀ j, M.col j = 0 ∨ ∃ k, M.col j = M.col (c k)) :
    M.rank = Fintype.card D := by
  classical
  apply le_antisymm
  · rw [rank_eq_finrank_span_cols]
    let p := fun d => M.col (c d)
    have he : Submodule.span K (Set.range M.col) ≤ Submodule.span K (Set.range p) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      rcases hs j with h | ⟨k, h⟩
      · rw [h]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨k, h.symm⟩
    refine (Submodule.finrank_mono he).trans ((finrank_span_le_card _).trans ?_)
    rw [Set.toFinset_card]
    exact Fintype.card_range_le p
  · have hr : (M.submatrix r c).rank = Fintype.card D := by
      apply rank_of_axes
      intro d
      refine ⟨d, v d, hv d, ?_⟩
      funext i
      rw [Matrix.col_apply, Matrix.submatrix_apply, hp, Pi.single_apply]
    exact hr.ge.trans (M.rank_submatrix_le r c)

abbrev Pivot (K : Type) [Field K] := Option (Option (Option (Slope K)))

theorem pivot_card (K : Type) [Field K] [DecidableEq K] [Fintype K] :
    Fintype.card (Pivot K) = Fintype.card K + 1 := by
  have eq : Finset.univ.filter (fun a : K => a ≠ 0 ∧ a ≠ 1) =
      Finset.univ \ {0, 1} := by
    ext x
    simp
  have he := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ ({0, 1} : Finset K))
  rw [Finset.card_pair zero_ne_one, Finset.card_univ] at he
  unfold Pivot Slope
  rw [Fintype.card_option, Fintype.card_option, Fintype.card_option, Fintype.card_subtype, eq]
  omega

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (s : Equiv.Perm I) (cl : I → J) (pos : I → Bool) (i : I) (b : Bool)

/-- The Boolean index selects either the numerator switch or the scale switch. -/
def update : Matrix (Label I J (Slope K)) (Tail I J (Slope K)) K :=
  witnessMatrix s cl pos (Pi.single i (if b then 1 else 0))
    (Pi.single i (if b then 0 else 1))

def pivotRow : Pivot K → Label I J (Slope K)
  | none => .hub i
  | some none => if b then .clause (cl i) else .guard i
  | some (some none) => .copy (if pos i then i else s i)
  | some (some (some a)) => .ban i a

def pivotCol : Pivot K → Tail I J (Slope K)
  | none => if b then .pureClause (cl i) else .pureGuard i
  | some none => if b then .mixedClause i else .mixedGuard i
  | some (some none) => .pureHub i
  | some (some (some a)) => .mixedBan i a

def pivotValue : Pivot K → K
  | none | some none => 1
  | some (some none) => if b then -1 else 1
  | some (some (some a)) => if b then 1 else -a.val

omit [DecidableEq K] in
theorem pivot_ne (d : Pivot K) : pivotValue b d ≠ 0 := by
  rcases d with _ | (_ | (_ | a)) <;> cases b <;> simp [pivotValue]
  exact a.property.1

set_option maxHeartbeats 600000 in
theorem pivot_entry (hi : s i ≠ i) (d e : Pivot K) :
    update s cl pos i b (pivotRow s cl pos i b d) (pivotCol cl i b e) =
      if d = e then pivotValue b e else 0 := by
  rcases d with _ | (_ | (_ | a)) <;> rcases e with _ | (_ | (_ | z)) <;>
    cases b <;> simp [update, witnessMatrix, columns, pivotRow, pivotCol, pivotValue, Pi.single_apply]

  cases h : pos i <;> simp [hi, Ne.symm hi]

theorem pivot_cover (t : Tail I J (Slope K)) :
    (update s cl pos i b).col t = 0 ∨
      ∃ d, (update s cl pos i b).col t = (update s cl pos i b).col (pivotCol cl i b d) := by
  cases t with
  | pureClause j =>
    cases b
    · left
      funext r
      cases r <;> simp [update, witnessMatrix, columns]
    · by_cases h : cl i = j
      · exact Or.inr ⟨none, by rw [← h]; rfl⟩
      left
      funext r
      cases r with
      | hub a =>
        by_cases he : a = i
        · simp [update, witnessMatrix, columns, he, h]
        · simp [update, witnessMatrix, columns, Pi.single_apply, he]
      | _ => rfl
  | pureHub a =>
    by_cases h : a = i
    · exact Or.inr ⟨some (some none), by rw [h]; rfl⟩
    left
    change columns s cl pos _ _ (.pureHub a) = _
    simp [columns, Pi.single_eq_of_ne h]
  | mixedBan a u =>
    by_cases h : a = i
    · exact Or.inr ⟨some (some (some u)), by rw [h]; rfl⟩
    left
    funext r
    simp [update, witnessMatrix, columns, Pi.single_eq_of_ne h]
  | mixedGuard a =>
    by_cases h : a = i
    · cases b
      · exact Or.inr ⟨some none, by rw [h]; rfl⟩
      · left
        funext r
        simp [update, witnessMatrix, columns]
    left
    funext r
    simp [update, witnessMatrix, columns, Pi.single_eq_of_ne h]
  | pureGuard a =>
    by_cases h : a = i
    · cases b
      · exact Or.inr ⟨none, by rw [h]; rfl⟩
      · left
        funext r
        simp [update, witnessMatrix, columns]
    left
    funext r
    simp [update, witnessMatrix, columns, Pi.single_eq_of_ne h]
  | mixedClause a =>
    by_cases h : a = i
    · cases b
      · left
        funext r
        simp [update, witnessMatrix, columns]
      · exact Or.inr ⟨some none, by rw [h]; rfl⟩
    left
    funext r
    simp [update, witnessMatrix, columns, Pi.single_eq_of_ne h]

theorem update_rank (K : Type) [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [Fintype J] (hi : s i ≠ i) :
    (update (K := K) s cl pos i b).rank = Fintype.card K + 1 :=
  (pivot_rank _ _ _ _ (pivot_ne b) (pivot_entry s cl pos i b hi)
    (pivot_cover s cl pos i b)).trans (pivot_card K)

theorem numerator_entry (hi : s i ≠ i) (k : I) :
    update (K := K) s cl pos k b (.copy (if pos i then s i else i)) (.pureHub i) =
      if i = k then if b then 1 else 0 else 0 := by
  cases h : pos i <;> simp [update, witnessMatrix, columns, Pi.single_apply, h, hi, Ne.symm hi]

theorem scale_entry (k : I) :
    update (K := K) s cl pos k b (.guard i) (.mixedGuard i) =
      if i = k then if b then 0 else 1 else 0 := by
  simp [update, witnessMatrix, columns, Pi.single_apply]

theorem update_independent (K : Type) [Field K] [DecidableEq K] [Fintype I]
    (hs : ∀ k, s k ≠ k) :
    LinearIndependent K (fun t : Bool × I => update (K := K) s cl pos t.2 t.1) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf t
  rw [Fintype.sum_prod_type, Fintype.sum_bool] at hf
  rcases t with ⟨_ | _, k⟩
  · have he := congrArg (fun M : Matrix (Label I J (Slope K)) (Tail I J (Slope K)) K =>
      M (.guard k) (.mixedGuard k)) hf
    simpa [Matrix.sum_apply, scale_entry] using he
  · have he := congrArg (fun M : Matrix (Label I J (Slope K)) (Tail I J (Slope K)) K =>
      M (.copy (if pos k then s k else k)) (.pureHub k)) hf
    simpa [Matrix.sum_apply, numerator_entry s cl pos k true (hs k),
      numerator_entry s cl pos k false (hs k)] using he

end TensorRigidity.Switch
