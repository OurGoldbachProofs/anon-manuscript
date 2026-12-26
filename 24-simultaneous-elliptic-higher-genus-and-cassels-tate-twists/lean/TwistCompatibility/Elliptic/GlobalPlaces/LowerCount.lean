import TwistCompatibility.Elliptic.GlobalPlaces.LowerChain

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine.Chain
open TwistCompatibility.Upstream.Graph (Data)

variable {K : Type} [Field K] {m : ℕ}

def diagonal (t : K) : VectorTwo K := ![t,t]
def axis (i : ℕ) (t : K) : VectorTwo K :=
  if i%2 = 0 then ![0,t] else ![t,0]

theorem axis_inj (i : ℕ) : Function.Injective (axis (K := K) i) := by
  intro x y h
  unfold axis at h
  split at h
  · exact congrFun h 1
  exact congrFun h 0

theorem diagonal_inj {K : Type} : Function.Injective (diagonal (K := K)) :=
  fun _ _ h => congrFun h 0

theorem meet (i : ℕ) :
    Set.range (diagonal (K := K)) ∩ Set.range (axis i) = {0} := by
  ext v
  constructor
  · rintro ⟨⟨t,rfl⟩,u,h⟩
    have ht : t = 0 := by
      unfold axis at h
      split at h
      · exact (congrFun h 0).symm
      exact (congrFun h 1).symm
    subst t
    exact Set.mem_singleton_iff.mpr (by ext j; fin_cases j <;> rfl)
  rintro (rfl : v = 0)
  exact ⟨⟨0,by ext j; fin_cases j <;> rfl⟩,
    ⟨0,by unfold axis; split <;> ext j <;> fin_cases j <;> rfl⟩⟩

/-- Independent nonterminal running totals, constrained only to the appropriate
union of two lines. The first and the final running total are zero. -/
abbrev Path (K : Type) [Field K] (m : ℕ) :=
  ∀ i : Fin m, {x : VectorTwo K // cone (i.val+1) x = 0}

def extend (u : Path K m) (j : ℕ) : VectorTwo K :=
  if h : 0 < j ∧ j ≤ m then (u ⟨j-1,by omega⟩).val else 0

def differences (u : Path K m) (i : Fin (m+1)) : VectorTwo K :=
  extend u (i.val+1) - extend u i.val

theorem integrate (u : Path K m) (j : ℕ) (hj : j ≤ m+1) :
    acc (differences u) j = extend u j := by
  induction j with
  | zero => simp [start,extend]
  | succ j ih =>
    let i : Fin (m+1) := ⟨j,hj⟩
    change acc (differences u) (i.val+1) = _
    rw [advance,differences,ih (show i.val ≤ m+1 from i.isLt.le),add_sub_cancel]

theorem extend_eq (u : Path K m) (j : ℕ) : cone j (extend u j) = 0 := by
  unfold extend
  split
  · rename_i hj
    have h := (u ⟨j-1,by omega⟩).property
    simp only [Nat.sub_add_cancel hj.1] at h
    exact h
  simp [cone]

variable [CharP K 2]

theorem two_lines (i : ℕ) : {x : VectorTwo K | cone i x = 0} =
    Set.range diagonal ∪ Set.range (axis i) := by
  ext v
  simp only [Set.mem_ofPred_eq,cone,mul_eq_zero,Set.mem_union,Set.mem_range]
  constructor
  · rintro (h|h)
    · have he : v 0 = v 1 := add_right_cancel (h.trans (CharTwo.add_self_eq_zero _).symm)
      exact Or.inl ⟨v 1,by ext j; fin_cases j <;> simp [diagonal,he]⟩
    right
    unfold axis
    split at h
    · rename_i e
      exact ⟨v 1,by rw [ite_eq_left e]; ext j; fin_cases j <;> simp [h]⟩
    rename_i e
    exact ⟨v 0,by rw [ite_eq_right e]; ext j; fin_cases j <;> simp [h]⟩
  rintro (⟨t,rfl⟩|⟨t,rfl⟩)
  · exact Or.inl (CharTwo.add_self_eq_zero t)
  right
  unfold axis
  split <;> rfl

theorem cone_count [Fintype K] (i : ℕ) :
    Nat.card {x : VectorTwo K // cone i x = 0} = 2 * Fintype.card K - 1 := by
  change Nat.card ↥{x : VectorTwo K | cone i x = 0} = _
  rw [Nat.card_coe_set_eq {x : VectorTwo K | cone i x = 0},two_lines]
  have h := Set.ncard_union_add_ncard_inter (Set.range (diagonal (K := K))) (Set.range (axis i))
  rw [meet,Set.ncard_singleton,Set.ncard_range_of_injective diagonal_inj,
    Set.ncard_range_of_injective (axis_inj i),Nat.card_eq_fintype_card] at h
  omega

theorem differences_good (u : Path K m) : good (differences u) := by
  rw [good_iff,integrate u (m+1) le_rfl]
  constructor
  · simp [extend]
  intro i
  rw [integrate _ _ i.isLt,integrate _ _ i.isLt.le,extend_eq,extend_eq,zero_add]

def running (v : {v : Fin (m+1) → VectorTwo K // good v}) : Path K m :=
  fun i => ⟨acc v.val (i.val+1),cone_zero _ v.property _ (by omega)⟩

theorem recover (v : {v : Fin (m+1) → VectorTwo K // good v}) (j : ℕ) (hj : j ≤ m+1) :
    extend (running v) j = acc v.val j := by
  unfold extend
  split
  · rename_i he
    simp only [running,Nat.sub_add_cancel he.1]
  rename_i he
  rcases (show j = 0 ∨ j = m+1 by omega) with rfl|rfl
  · exact (start _).symm
  exact ((good_iff _).mp v.property).1.symm

def chainEquiv : Path K m ≃ {v : Fin (m+1) → VectorTwo K // good v} where
  toFun u := ⟨differences u,differences_good u⟩
  invFun := running
  left_inv u := by
    funext i
    apply Subtype.ext
    change acc (differences u) (i.val+1) = _
    rw [integrate _ _ (by omega)]
    simp [extend,i.isLt]
  right_inv v := by
    apply Subtype.ext
    funext i
    change differences (running v) i = _
    rw [differences,recover _ _ i.isLt,recover _ _ i.isLt.le,advance,add_sub_cancel_left]

theorem exact_count (K : Type) [Field K] [CharP K 2] [Fintype K] (m : ℕ) :
    Nat.card {v // (ports K).Locus (data K m) 0 Finset.univ 0 v} =
      (2*Fintype.card K-1)^m := by
  change Nat.card {v : Fin (m+1) → VectorTwo K // good v} = _
  rw [Nat.card_congr chainEquiv.symm,Path,Nat.card_pi]
  simp only [cone_count,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

end TwistCompatibility.Elliptic.Boundary.EqNine.Chain
