import TwistCompatibility.Elliptic.Boundary.EqCounting

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine.Examples
open Matrix
open TwistCompatibility.Upstream.Graph (Data pair quadric)
open TwistCompatibility.Upstream.Frequency (Col Args)

variable (K : Type) [Field K] (m : ℕ)

/-- All sites are lower, the two output rows are zero and the all-ones row. -/
def lowerData : Data K (m+1) where
  e := 0
  s := 0
  W := 0
  C _ := LinearEquiv.refl K _
  line := 0
  symp _ _ _ := rfl
  reciprocity := by intros; simp

def exampleFamily (t : K) : Problem K 2 (m+1) 0 (m+1) where
  D := lowerData K m
  upper := Fin.elim0
  lower := id
  upper_one := fun i => i.elim0
  lower_zero _ := rfl
  lower_diag _ := rfl
  G := 0
  B := 0
  tx := 0
  ty := 0
  bx := fun _ => t
  by' := 0
  U := 0
  W := Matrix.of fun i _ => if i = 0 then 0 else 1
  cx := 0
  cy := ![0,((m+1 : ℕ) : K)*t]

variable {K m}

theorem example_rank (t : K) : (exampleFamily K m t).outputRank = 1 := by
  let A := exampleFamily K m t
  let M := fromCols A.U A.W
  have hs : Set.range M.row = {0,M.row 1} := by
    have h : M.row 0 = 0 := by
      ext (i|i)
      · exact i.elim0
      · simp [M,A,exampleFamily]
    ext x
    simp only [Set.mem_range,Fin.exists_fin_two,Set.mem_insert_iff,Set.mem_singleton_iff,h,eq_comm]
  have hn : M.row 1 ≠ 0 := by
    intro h
    have e := congrFun h (.inr 0)
    simp [M,A,exampleFamily] at e
  change M.rank = _
  rw [rank_eq_finrank_span_row,hs,Submodule.span_insert_zero,finrank_span_singleton hn]

def balance (x : Col K m) : Col K (m+1) := Fin.cons (-(∑ i, x i)) x

theorem balance_total (x : Col K m) : ∑ j, balance x j = 0 := by
  simp [balance,Fin.sum_univ_succ]

theorem balance_recover (u : Col K (m+1)) (h : ∑ i, u i = 0) : balance (u ∘ Fin.succ) = u := by
  rw [Fin.sum_univ_succ,add_eq_zero_iff_eq_neg] at h
  ext i
  cases i using Fin.cases with
  | zero => simpa [balance] using h.symm
  | succ j => simp [balance]

theorem example_outputs (t : K) (u v : Col K (m+1)) :
    let A := exampleFamily K m t
    (A.W *ᵥ u = A.cx ∧ A.W *ᵥ v = A.cy) ↔
    ((∑ i, u i) = 0 ∧ (∑ i, v i) = ((m+1 : ℕ) : K)*t) := by
  simp [funext_iff,Fin.forall_fin_two,exampleFamily,mulVec,dotProduct]

variable [CharP K 2]

theorem example_solutions (z : Args K 0 (m+1)) :
    (exampleFamily K m 1).solutions z ↔ (∑ i, z.2.2.1 i) = 0 ∧ z.2.2.2 = 1 := by
  rcases z with ⟨x,y,u,v⟩
  have h (j : Fin (m+1)) : (exampleFamily K m 1).bottom (x,y,u,v) j ↔ v j = 1 := by
    simp [Problem.bottom,exampleFamily,localForm,lowerData,pair,quadric,add_eq_zero_iff_eq_neg,
      CharTwo.neg_eq]
  have he := example_outputs (1:K) u v
  dsimp only at he
  rw [Problem.solutions]
  dsimp only
  have hz : (exampleFamily K m 1).U = 0 := rfl
  rw [hz,zero_mulVec,zero_add,zero_mulVec,zero_add,← and_assoc,he]
  simp only [h,IsEmpty.forall_iff,true_and,mul_one]
  constructor
  · exact fun h => ⟨h.1.1,funext h.2⟩
  · rintro ⟨hu,rfl⟩
    simp [hu]

def solutionEquiv (K : Type) [Field K] [CharP K 2] (m : ℕ) :
    Col K m ≃ {z // (exampleFamily K m 1).solutions z} where
  toFun x := ⟨(0,0,balance x,1),(example_solutions _).mpr ⟨balance_total x,rfl⟩⟩
  invFun z := z.val.2.2.1 ∘ Fin.succ
  left_inv x := by ext j; simp [balance]
  right_inv z := by
    obtain ⟨hu,hv⟩ := (example_solutions _).mp z.property
    apply Subtype.ext
    exact Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _)
      (Prod.ext (balance_recover _ hu) hv.symm))

/-- Every number of lower rows occurs with the full exponent b₀ - ρ. -/
theorem exponent_sharp (K : Type) [Field K] [Fintype K] [CharP K 2] (m : ℕ) :
    let A := exampleFamily K m 1
    A.outputRank = 1 ∧ Nat.card {z // A.solutions z} = Fintype.card K ^ (m+1-A.outputRank) := by
  intro A
  refine ⟨example_rank _,?_⟩
  rw [show A.outputRank = 1 from example_rank _,Nat.card_congr (solutionEquiv K m).symm,
    Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Nat.add_sub_cancel]

/-- Removing only the lower nonvanishing conditions. -/
def unrestricted {a b n k : ℕ} (A : Problem K a b n k) (z : Args K n b) : Prop :=
  let (x,y,u,v) := z
  A.U *ᵥ x + A.W *ᵥ u = A.cx ∧ A.U *ᵥ y + A.W *ᵥ v = A.cy ∧
    (∀ i, localForm A.D (A.upper i) (x i) (y i) (A.input x u A.tx i) (A.input y v A.ty i) = 0) ∧
    ∀ j, localForm A.D (A.lower j) (u j) (v j) ((A.B *ᵥ x) j + A.bx j)
      ((A.B *ᵥ y) j + A.by' j) = 0

omit [CharP K 2] in
theorem zero_inputs (z : Args K 0 (m+1)) :
    unrestricted (exampleFamily K m 0) z ↔
      (∑ i, z.2.2.1 i) = 0 ∧ (∑ i, z.2.2.2 i) = 0 := by
  rcases z with ⟨x,y,u,v⟩
  have he := example_outputs (0:K) u v
  dsimp only at he
  rw [unrestricted]
  dsimp only
  have hz : (exampleFamily K m 0).U = 0 := rfl
  rw [hz,zero_mulVec,zero_add,zero_mulVec,zero_add,← and_assoc,he]
  simp [exampleFamily,localForm,lowerData,quadric,pair]

def unrestrictedEquiv (K : Type) [Field K] (m : ℕ) :
    (Col K m × Col K m) ≃ {z // unrestricted (exampleFamily K m 0) z} where
  toFun x := ⟨(0,0,balance x.1,balance x.2),
    (zero_inputs _).mpr ⟨balance_total x.1,balance_total x.2⟩⟩
  invFun z := (z.val.2.2.1 ∘ Fin.succ,z.val.2.2.2 ∘ Fin.succ)
  left_inv x := by ext j <;> simp [balance]
  right_inv z := by
    obtain ⟨hu,hv⟩ := (zero_inputs _).mp z.property
    apply Subtype.ext
    exact Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _)
      (Prod.ext (balance_recover _ hu) (balance_recover _ hv)))

/-- The omitted hypothesis would double the exponent. With four lower
rows this gives q^6, beating every field-independent multiple of q^3. -/
theorem unrestricted_count (K : Type) [Field K] [Fintype K] (m : ℕ) :
    Nat.card {z // unrestricted (exampleFamily K m 0) z} = Fintype.card K ^ (2*m) ∧
      Nat.card {z // (exampleFamily K m 0).solutions z} = 0 := by
  constructor
  · rw [Nat.card_congr (unrestrictedEquiv K m).symm,Nat.card_eq_fintype_card,
      Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,two_mul,pow_add]
  · apply Nat.card_eq_zero.mpr
    left
    constructor
    rintro ⟨⟨x,y,u,v⟩,_,_,_,h⟩
    have hm := (h 0).1
    simp [exampleFamily] at hm

theorem four_counterexample (C : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2),
      let A := exampleFamily K 3 0
      C * Fintype.card K ^ (4-A.outputRank) < Nat.card {z // unrestricted A z} := by
  let K := GaloisField 2 (C+1)
  let : Fintype K := Fintype.ofFinite K
  refine ⟨K,inferInstance,inferInstance,inferInstance,?_⟩
  have hp : C < Fintype.card K := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 (C+1) (Nat.succ_ne_zero _)]
    exact lt_trans (Nat.lt_succ_self C) Nat.lt_two_pow_self
  intro A
  rw [show A.outputRank = 1 from example_rank _,(unrestricted_count K 3).1,
    show 2*3 = 3+3 from rfl,pow_add]
  have h : C < Fintype.card K ^ 3 := hp.trans_le (Nat.le_self_pow (by decide) _)
  exact Nat.mul_lt_mul_of_pos_right h (by positivity)

end TwistCompatibility.Elliptic.Boundary.EqNine.Examples
