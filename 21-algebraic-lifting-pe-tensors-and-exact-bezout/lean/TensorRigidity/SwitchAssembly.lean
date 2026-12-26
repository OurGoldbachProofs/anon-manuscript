import TensorRigidity.SwitchRank

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Switch

open Matrix

variable {K I J V : Type} [Field K] [DecidableEq K] [DecidableEq I] [DecidableEq J]
    (s : Equiv.Perm I) (cl : I → J) (pos : I → Bool)

abbrev AllTails (I J S : Type) := Tail I J S ⊕ I × Option (Option S)

/-- Coefficients of the remaining hub columns. The first two are the tails
with one copy label, the others are pure forbidden-slope labels. -/
def hubValue (x y : I → K) (i : I) : Option (Option (Slope K)) → K
  | none => y i - x i
  | some none => x i
  | some (some a) => x i - a.val * y i

/-- One column per potentially nonzero tail type, omitting repeated permutations. -/
def reduced (x y : I → K) : Matrix (Label I J (Slope K)) (AllTails I J (Slope K)) K :=
  Matrix.of fun r t => match t with
    | .inl c => columns s cl pos x y c r
    | .inr (i, a) => (Pi.single (.hub i) (hubValue x y i a) : Label I J (Slope K) → K) r

def pencil : (Bool × I → K) →ₗ[K] Matrix (Label I J (Slope K)) (AllTails I J (Slope K)) K where
  toFun w := reduced s cl pos (fun i => w (true, i)) (fun i => w (false, i))
  map_add' v w := by
    ext r t
    rcases t with c | ⟨i, a⟩
    · cases c with
      | pureClause j =>
        cases r <;> simp [reduced, columns]
        split <;> simp
      | _ => simp [reduced, columns, Pi.single_add, mul_add, add_sub_add_comm, add_add_add_comm]
    · rcases a with _ | (_ | a) <;>
        simp [reduced, hubValue, Pi.single_add, mul_add, add_sub_add_comm]
  map_smul' c w := by
    ext r t
    rcases t with z | ⟨i, a⟩
    · cases z with
      | pureClause j =>
        cases r <;> simp [reduced, columns]
      | _ => simp [reduced, columns, Pi.single_apply, mul_add, mul_sub, mul_left_comm, mul_ite]
    · rcases a with _ | (_ | a) <;>
        simp [reduced, hubValue, Pi.single_apply, mul_sub, mul_left_comm, mul_ite]

def switch (t : Bool × I) : Matrix (Label I J (Slope K)) (AllTails I J (Slope K)) K :=
  pencil s cl pos (Pi.single t 1)

theorem switch_eq (i : I) (b : Bool) :
    switch (K := K) s cl pos (b, i) =
      reduced s cl pos (Pi.single i (if b then 1 else 0)) (Pi.single i (if b then 0 else 1)) := by
  change reduced _ _ _ _ _ = _
  congr 1 <;> funext k <;> cases b <;> simp [Pi.single_apply]

theorem independent (K : Type) [Field K] [DecidableEq K] [Fintype I]
    (hs : ∀ i, s i ≠ i) : LinearIndependent K (switch (K := K) s cl pos) := by
  let p : Matrix (Label I J (Slope K)) (AllTails I J (Slope K)) K →ₗ[K]
      Matrix (Label I J (Slope K)) (Tail I J (Slope K)) K :=
    { toFun := fun M => M.submatrix id Sum.inl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearIndependent.of_comp p
  have h : p ∘ switch s cl pos = fun t : Bool × I => update s cl pos t.2 t.1 := by
    funext t
    rcases t with ⟨b, i⟩
    rw [Function.comp_apply, switch_eq]
    rfl
  rw [h]
  exact update_independent s cl pos K hs

variable [Fintype I] [Fintype K] [Fintype J] (x y : I → K)

theorem rank_eq_of_hubs
    (h : ∀ i, x i ≠ 0 ∨ y i ≠ 0 →
      ∃ c u, u ≠ 0 ∧ (witnessMatrix s cl pos x y).col c = Pi.single (.hub i) u) :
    (reduced s cl pos x y).rank = (witnessMatrix s cl pos x y).rank := by
  apply le_antisymm
  · rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    rcases t with c | ⟨i, a⟩
    · exact Submodule.subset_span ⟨c, rfl⟩
    change (Pi.single (.hub i) (hubValue x y i a) : Label I J (Slope K) → K) ∈ _
    by_cases ha : x i ≠ 0 ∨ y i ≠ 0
    · obtain ⟨c, u, hu, hc⟩ := h i ha
      have he : Pi.single (.hub i) (hubValue x y i a) =
          (hubValue x y i a / u) • (witnessMatrix s cl pos x y).col c := by
        rw [hc, ← Pi.single_smul', smul_eq_mul, div_mul_cancel₀ _ hu]
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
    · push Not at ha
      rcases a with _ | (_ | a) <;> simp [hubValue, ha.1, ha.2]
  · exact (reduced s cl pos x y).rank_submatrix_le id Sum.inl

theorem reduced_full :
    (reduced s cl pos x y).rank = Fintype.card (Label I J (Slope K)) ↔ Full s cl pos x y := by
  constructor
  · intro h
    have hy (i : I) : y i ≠ 0 := by
      obtain ⟨t, ht⟩ := entry_of_rank _ h (.guard i)
      rcases t with c | ⟨k, a⟩
      · cases c <;> simp [reduced, columns, Pi.single_apply] at ht
        obtain ⟨rfl, he⟩ := ht
        exact he
      · simp [reduced, Pi.single_apply] at ht
    rw [rank_eq_of_hubs s cl pos x y (fun i _ => ⟨.pureGuard i, y i, hy i, rfl⟩)] at h
    exact h
  · intro h
    rw [rank_eq_of_hubs s cl pos x y (fun i _ =>
      ⟨.pureGuard i, y i, (full_allowed s cl pos x y h i).1, rfl⟩)]
    exact h

theorem switch_rank (K : Type) [Field K] [DecidableEq K] [Fintype K]
    (t : Bool × I) (hi : s t.2 ≠ t.2) :
    (switch (K := K) s cl pos t).rank = Fintype.card K + 1 := by
  rcases t with ⟨b, i⟩
  rw [switch_eq, rank_eq_of_hubs]
  · exact update_rank s cl pos i b K hi
  intro k hk
  by_cases h : k = i
  · subst k
    cases b
    · refine ⟨.pureGuard i, 1, one_ne_zero, ?_⟩
      funext r
      simp [witnessMatrix, columns]
    · refine ⟨.pureClause (cl i), 1, one_ne_zero, ?_⟩
      funext r
      cases r with
      | hub j =>
        by_cases hj : j = i
        · simp [witnessMatrix, columns, hj]
        · simp [witnessMatrix, columns, Pi.single_apply, hj]
      | _ => simp [witnessMatrix, columns, Pi.single_apply]
  · simp [Pi.single_eq_of_ne h] at hk

omit [Fintype K] [Fintype J] in
theorem pencil_sum (w : Bool × I → K) :
    ∑ t, w t • switch (K := K) s cl pos t = pencil s cl pos w := by
  have he := congrArg (pencil s cl pos) ((Pi.basisFun K (Bool × I)).sum_repr w)
  simpa only [switch, map_sum, map_smul, Pi.basisFun_apply, Pi.basisFun_repr] using he

/-- The full-row-rank decision problem for the explicit homogeneous matrix pencil
is equivalent to satisfiability whenever occurrences of a variable form one cycle. -/
theorem switch_iff (K : Type) [Field K] [DecidableEq K] [Fintype K]
    (owner : I → V) (ho : Cycles s owner) :
    (∃ w : Bool × I → K, (∑ t, w t • switch (K := K) s cl pos t).rank =
      Fintype.card (Label I J (Slope K))) ↔ ∃ b, Satisfies owner cl pos b := by
  rw [← assignment_iff s cl pos K owner ho]
  simp_rw [pencil_sum]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨fun i => w (true, i), fun i => w (false, i), (reduced_full s cl pos _ _).mp hw⟩
  · rintro ⟨u, v, h⟩
    exact ⟨fun t => if t.1 then u t.2 else v t.2, (reduced_full s cl pos u v).mpr h⟩

end TensorRigidity.Switch
