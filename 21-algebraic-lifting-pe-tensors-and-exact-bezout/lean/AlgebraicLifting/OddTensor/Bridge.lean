import AlgebraicLifting.OddTensor.Cramer
import AlgebraicLifting.OddTensor.Orbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.OddTensor

open Matrix
variable {A B K : Type} [Fintype A] [Fintype B] [Field K] {d : ℕ}

def flat (T : (Fin (d+1) → A) → K) : Matrix A (Fin d → A) K :=
  Matrix.of fun i b => T (Fin.cons i b)

def DiagLaw (M : Matrix A B K) (t : A → K) (m : ℕ) :=
  ∀ y : A → K, (∀ b, y ⬝ᵥ M.col b = 0) → ∑ i, t i * y i ^ m = 0

theorem flattenLaw (T : (Fin (d+1) → A) → K) (t : A → K)
    (he : ∀ x, evalDiag T x = ∑ i, t i * x i ^ (d+1)) :
    DiagLaw (flat T) t (d+1) := by
  intro y hy
  rw [← he, evalDiag, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => A)),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← zero_mul (∏ j, y (b j)), ← hy b, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change T (Fin.cons i b) * (∏ j, y (Fin.cons (α := fun _ => A) i b j)) =
    y i * T (Fin.cons i b) * _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

theorem chooseColumns {A : Type} (M : Matrix A B K) :
    ∃ (κ : Type) (_ : Fintype κ) (c : κ → B),
      Fintype.card κ = M.rank ∧ LinearIndependent K (M.col ∘ c) ∧
      Submodule.span K (Set.range (M.col ∘ c)) = Submodule.span K (Set.range M.col) := by
  obtain ⟨κ, c, hc, he, hi⟩ := exists_linearIndependent' K M.col
  let := Fintype.ofInjective c hc
  refine ⟨κ, inferInstance, c, ?_, hi, he⟩
  rw [rank_eq_finrank_span_cols, ← he]
  exact linearIndependent_iff_card_eq_finrank_span.mp hi

open scoped Classical in
theorem chooseMinor [DecidableEq A] (M : Matrix A B K) :
    ∃ (s : Finset A) (c : ↥s → B),
      s.card = M.rank ∧ (M.transpose.submatrix c Subtype.val).det ≠ 0 ∧
      Submodule.span K (Set.range (M.col ∘ c)) = Submodule.span K (Set.range M.col) := by
  obtain ⟨κ, hκ, c, hc, hi, he⟩ := chooseColumns M
  let N := (M.submatrix id c).transpose
  have hr : N.rank = M.rank := by
    rw [← hc]
    unfold N
    rw [rank_transpose, rank_eq_finrank_span_cols]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hi).symm
  obtain ⟨ι, hι, a, ha, hl, _⟩ := chooseColumns N
  have inj : Function.Injective a := by
    intro i j h
    exact hl.injective (congrArg N.col h)
  let s := Finset.univ.image a
  let e : ι ≃ ↥s := Equiv.ofBijective (fun i => ⟨a i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => inj (congrArg Subtype.val h), by
      intro i
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.property
      exact ⟨j, Subtype.ext hj⟩⟩
  have hs : Fintype.card ↥s = M.rank := (Fintype.card_congr e).symm.trans (ha.trans hr)
  let u := Fintype.equivOfCardEq (hs.trans hc.symm)
  refine ⟨s, c ∘ u, by simpa using hs, ?_, ?_⟩
  · rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_col_iff_isUnit]
    have hli : LinearIndependent K (fun i : ↥s => N.col i.val) := by
      have eq : (fun i : ↥s => N.col i.val) = (N.col ∘ a) ∘ e.symm := by
        funext i
        exact congrArg N.col (congrArg Subtype.val (e.apply_symm_apply i)).symm
      rw [eq]
      exact hl.comp _ e.symm.injective
    exact hli.map' (LinearEquiv.funCongrLeft K K u).toLinearMap
      (LinearEquiv.ker _)
  · rw [← he, ← Function.comp_assoc, Set.range_comp, u.surjective.range_eq, Set.image_univ]

variable [DecidableEq A]

def joinVec (s : Finset A) (v : ↥s → K) (y : {i // i ∉ s} → K) (i : A) : K :=
  if h : i ∈ s then v ⟨i,h⟩ else y ⟨i,h⟩

@[simp] theorem left_join {A : Type} [DecidableEq A] {K : Type} (s : Finset A)
    (v : ↥s → K) (y : {i // i ∉ s} → K) (i : ↥s) :
    (@joinVec A K _ s v y i.val) = v i := by simp [joinVec, i.property]

@[simp] theorem right_join {A : Type} [DecidableEq A] {K : Type} (s : Finset A)
    (v : ↥s → K) (y : {i // i ∉ s} → K) (i : {i // i ∉ s}) :
    (@joinVec A K _ s v y i.val) = y i := by simp [joinVec, i.property]

theorem nullEquation {B : Type} (M : Matrix A B K) (s : Finset A) (c : ↥s → B)
    (he : Submodule.span K (Set.range (M.col ∘ c)) = Submodule.span K (Set.range M.col))
    (w : ↥s → K) (x : {i // i ∉ s} → K) {m : ℕ} (hm : 0 < m)
    (hl : DiagLaw M (joinVec s w x) m) (j : {i // i ∉ s}) :
    let U := M.transpose.submatrix c Subtype.val
    let b := fun i => -M j.val (c i)
    x j * U.det ^ m + ∑ i, w i * (U.cramer b i) ^ m = 0 := by
  intro U b
  have eq : Subtype.fintype (fun a => a ∈ s) = Finset.Subtype.fintype s := Subsingleton.elim _ _
  let y := joinVec s (U.cramer b) (fun k => if j = k then U.det else 0)
  have hc (i : ↥s) : y ⬝ᵥ M.col (c i) = 0 := by
    rw [dotProduct, ← Fintype.sum_subtype_add_sum_subtype (fun a => a ∈ s)]
    have ht := congrFun (U.mulVec_cramer b) i
    change (∑ k, M k.val (c i) * U.cramer b k) = U.det * -M j.val (c i) at ht
    simp only [y, left_join, right_join, Matrix.col_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [mul_comm (U.cramer b _) _]
    rw [mul_neg] at ht
    rw [eq, ht, neg_add_cancel]
  have hn (k : B) : y ⬝ᵥ M.col k = 0 := by
    have hmem : M.col k ∈ Submodule.span K (Set.range (M.col ∘ c)) := by
      rw [he]
      exact Submodule.subset_span (Set.mem_range_self k)
    refine Submodule.span_induction (p := fun v _ => y ⬝ᵥ v = 0) ?_ ?_ ?_ ?_ hmem
    · intro v h
      obtain ⟨i, rfl⟩ := h
      exact hc i
    · exact dotProduct_zero _
    · intro v z _ _ hv hz; rw [dotProduct_add, hv, hz, add_zero]
    · intro a v _ hv; rw [dotProduct_smul, hv, smul_zero]
  have h := hl y hn
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a => a ∈ s), add_comm] at h
  simp only [y, left_join, right_join, ite_pow, zero_pow hm.ne', mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
  rw [eq] at h
  exact h

end AlgebraicLifting.OddTensor
