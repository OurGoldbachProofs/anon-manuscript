import AlgebraicLifting.Convex.Multilinearity

/-! Expansion on finite sums and the two-body volume polynomial. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Convex
open MeasureTheory Filter Topology Finset MixedVolume
open scoped Pointwise
variable {ι : Type} [Fintype ι]

open Function
def bodies (ι : Type) : AddSubmonoid (Set (ι → ℝ)) where
  carrier := {P | Body P}
  zero_mem' := Body.zero
  add_mem' := fun {_ _} h k => Body.add h k

def polarization (ι : Type) [Fintype ι] : (ι → bodies ι) →ₘₗ[ℕ] ℝ := by
  classical
  let f := fun A : ι → bodies ι => mixedVolume (fun j => (A j).val)
  have e (A : ι → bodies ι) (i : ι) (x : bodies ι) :
      f (update A i x) = mixedVolume (update (fun j => (A j).val) i x.val) := by
    unfold f
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]
  have add (A : ι → bodies ι) (i : ι) (x y : bodies ι) :
      f (update A i (x+y)) = f (update A i x) + f (update A i y) := by
    rw [e,e,e]
    exact mixed_add (fun j => (A j).property) i x.property y.property
  refine MultilinearMap.mk' f add ?_
  intro A i n x
  change f (update A i (n • x)) = n • f (update A i x)
  induction n with
  | zero => rw [zero_smul,zero_smul,e]; exact mixed_zero _ _
  | succ n ih => rw [succ_nsmul,succ_nsmul,add,ih]

theorem mixed_sum {α : ι → Type} [∀ i, Fintype (α i)] [DecidableEq ι]
    (A : ∀ i, α i → Set (ι → ℝ)) (h : ∀ i j, Body (A i j)) :
    mixedVolume (fun i => ∑ j, A i j) =
      ∑ r : ∀ i, α i, mixedVolume (fun i => A i (r i)) := by
  let g := fun i j => (⟨A i j,h i j⟩ : bodies ι)
  have he := (polarization ι).map_sum g
  change mixedVolume (fun i => (∑ j, g i j).val) = _ at he
  simp only [AddSubmonoid.coe_finsetSum] at he
  exact he

variable [DecidableEq ι] {P Q : Set (ι → ℝ)}

def pattern (P Q : Set (ι → ℝ)) (s : Finset ι) (i : ι) := if i ∈ s then Q else P

omit [Fintype ι] in
theorem pattern_body (p : Body P) (q : Body Q) (s : Finset ι) (i : ι) :
    Body (pattern P Q s i) := by unfold pattern; split <;> assumption

theorem pattern_eq (P Q : Set (ι → ℝ)) {s u : Finset ι} (h : s.card = u.card) :
    mixedVolume (pattern P Q s) = mixedVolume (pattern P Q u) := by
  let e : {i // i ∈ s} ≃ {i // i ∈ u} := equivOfCardEq h
  rw [← mixed_perm (pattern P Q u) e.extendSubtype]
  congr 1
  funext i
  by_cases hi : i ∈ s
  · simp [pattern,hi,e.extendSubtype_mem i hi]
  simp [pattern,hi,e.extendSubtype_not_mem i hi]


theorem mixed_smul_on (A : ι → Set (ι → ℝ)) (h : ∀ i, Body (A i)) {t : ℝ} (ht : 0 ≤ t)
    (s : Finset ι) :
    mixedVolume (fun i => if i ∈ s then t • A i else A i) =
      t^s.card * mixedVolume A := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    let B := fun j => if j ∈ s then t • A j else A j
    have hb (j) : Body (B j) := by
      unfold B; split
      · exact (h j).smul _
      exact h j
    have he : (fun j => if j ∈ insert i s then t • A j else A j) = update B i (t • A i) := by
      funext j; by_cases e : j = i <;> simp [e,B]
    have he' : update B i (A i) = B := by
      funext j; by_cases e : j = i <;> simp [e,B,hi]
    change mixedVolume B = _ at ih
    rw [he,mixed_smul hb i (h i) ht,he',ih,card_insert_of_notMem hi,pow_succ',mul_assoc]

theorem mixed_expand (p : Body P) (q : Body Q) {t : ℝ} (ht : 0 ≤ t) :
    (Fintype.card ι).factorial * volume.real (P + t • Q) =
      ∑ s ∈ (univ : Finset ι).powerset, t^s.card * mixedVolume (pattern P Q s) := by
  let X : ι → bodies ι := fun _ => ⟨t • Q,q.smul _⟩
  let Y : ι → bodies ι := fun _ => ⟨P,p⟩
  have h := p.add (q.smul t)
  rw [← mixedVolume_unmixed _ h.convex h.ne,add_comm P,powerset_univ]
  change polarization ι (X+Y) = _
  rw [MultilinearMap.map_add_univ]
  refine sum_congr rfl fun s _ => ?_
  rw [← mixed_smul_on _ (pattern_body p q s) ht]
  change mixedVolume (fun i => (s.piecewise X Y i).val) = _
  congr 1
  funext i
  by_cases hi : i ∈ s <;> simp [Finset.piecewise,pattern,X,Y,hi]

def mixedCoeff (P Q : Set (ι → ℝ)) (k : ℕ) : ℝ :=
  if h : ∃ s : Finset ι, s.card = k then mixedVolume (pattern P Q h.choose) else 0

theorem mixedCoeff_card (P Q : Set (ι → ℝ)) (s : Finset ι) :
    mixedCoeff P Q s.card = mixedVolume (pattern P Q s) := by
  have he : ∃ u : Finset ι, u.card = s.card := ⟨s,rfl⟩
  rw [mixedCoeff,dite_eq_left he]
  exact pattern_eq P Q he.choose_spec

/-- The coefficient counts all choices of the slots occupied by the second body.
The factorial on the left accounts for the polarization convention. -/
theorem volume_polynomial (p : Body P) (q : Body Q) {t : ℝ} (ht : 0 ≤ t) :
    (Fintype.card ι).factorial * volume.real (P + t • Q) =
      ∑ k ∈ range (Fintype.card ι + 1),
        (↑((Fintype.card ι).choose k) : ℝ) * t^k * mixedCoeff P Q k := by
  rw [mixed_expand p q ht]
  simp_rw [← mixedCoeff_card, sum_powerset_apply_card (fun k => t^k * mixedCoeff P Q k),
    card_univ,nsmul_eq_mul,mul_assoc]

end AlgebraicLifting.Convex
