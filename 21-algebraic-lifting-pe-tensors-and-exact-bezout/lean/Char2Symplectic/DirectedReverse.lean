import Char2Symplectic.DirectedMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Network
open Matrix Finset

variable {K ι β : Type} [Field K] [Fintype β]

abbrev Square (ι β K : Type) := Matrix (ι × β) (ι × β) K
abbrev Route (ι β : Type) := Equiv.Perm (ι × β)

def reciprocal (A : Square ι β K) := ∀ p q, p.1 ≠ q.1 → A p q = A q p

def cell (A : Square ι β K) (σ : Route ι β) (i : ι) := ∏ j, A (σ (i,j)) (i,j)

def outer [DecidableEq ι] (A : Square ι β K) (σ : Route ι β) (i : ι) :=
  ∏ j, if (σ (i,j)).1 = i then 1 else A (σ (i,j)) (i,j)

def inner [Fintype ι] [DecidableEq ι] (A : Square ι β K) (σ : Route ι β) (i : ι) :=
  ∏ p, if p.1 = i ∧ (σ p).1 = i then A (σ p) p else 1

theorem cellFactor [Fintype ι] [DecidableEq ι] (A : Square ι β K) (σ : Route ι β) (i : ι) :
    cell A σ i = outer A σ i * inner A σ i := by
  have h : inner A σ i = ∏ j, if (σ (i,j)).1 = i then A (σ (i,j)) (i,j) else 1 := by
    rw [inner, Fintype.prod_prod_type]
    refine Eq.trans (prod_eq_single i ?_ (by simp)) ?_
    · intro a _ ha
      simp [ha]
    · simp
  rw [h, outer, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  split <;> simp

theorem innerInverse [Fintype ι] [DecidableEq ι] (A : Square ι β K) (σ : Route ι β) (i : ι) :
    inner A σ⁻¹ i = inner Aᵀ σ i := by
  unfold inner
  symm
  refine Fintype.prod_equiv σ _ _ ?_
  intro p
  simp [and_comm]

theorem outerInverse [Fintype ι] [DecidableEq ι] (A : Square ι β K) (ha : reciprocal A) (σ : Route ι β) :
    ∏ i, outer A σ⁻¹ i = ∏ i, outer A σ i := by
  let f (τ : Route ι β) (p : ι × β) := if (τ p).1 = p.1 then 1 else A (τ p) p
  have h (τ : Route ι β) : ∏ i, outer A τ i = ∏ p, f τ p := by
    rw [Fintype.prod_prod_type]
    rfl
  rw [h, h]
  symm
  refine Fintype.prod_equiv σ _ _ ?_
  intro p
  simp [f]
  by_cases hp : (σ p).1 = p.1
  · simp [hp]
  · simp [hp, Ne.symm hp, ha _ _ hp]

theorem outerTranspose [DecidableEq ι] (A : Square ι β K) (ha : reciprocal A) (σ : Route ι β) (i : ι) :
    outer Aᵀ σ i = outer A σ i := by
  refine prod_congr rfl ?_
  intro j _
  split
  · rfl
  · exact (ha _ _ (by assumption)).symm

theorem cellReverse (D : Square ι β K) (hz : ∀ p q, p.1 ≠ q.1 → D p q = 0)
    (σ : Route ι β) (i : ι) (hn : cell D σ i ≠ 0) :
    cell D σ i = cell Dᵀ σ⁻¹ i := by
  have h (j : β) : (σ (i,j)).1 = i := by
    by_contra he
    exact hn (prod_eq_zero (mem_univ j) (hz (σ (i,j)) (i,j) he))
  let f := fun j : β => (σ (i,j)).2
  have hp (j : β) : σ (i,j) = (i,f j) := Prod.ext (h j) rfl
  have hf : Function.Injective f := by
    intro x y he
    have eq : σ (i,x) = σ (i,y) := by rw [hp, hp, he]
    exact congrArg Prod.snd (σ.injective eq)
  let g := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  refine Fintype.prod_equiv g _ _ ?_
  intro j
  change D (σ (i,j)) (i,j) = D (i,f j) (σ⁻¹ (i,f j))
  rw [← hp]
  simp

variable [CharP K 2]

theorem symCell (A : Square ι β K) (ha : reciprocal A) (σ : Route ι β) (i : ι) :
    cell (Aᵀ + A) σ⁻¹ i = cell (Aᵀ + A) σ i := by
  let D := Aᵀ + A
  have hz (p q : ι × β) (h : p.1 ≠ q.1) : D p q = 0 := by
    simp [D, ha _ _ h, CharTwo.add_self_eq_zero]
  have hs : Dᵀ = D := by simp [D, add_comm]
  by_cases h : cell D σ⁻¹ i ≠ 0
  · simpa only [hs, inv_inv] using cellReverse D hz σ⁻¹ i h
  by_cases h' : cell D σ i ≠ 0
  · simpa only [hs] using (cellReverse D hz σ i h').symm
  exact (not_ne_iff.mp h).trans (not_ne_iff.mp h').symm

theorem symFactor [DecidableEq ι] (A : Square ι β K) (ha : reciprocal A) (σ : Route ι β) (i : ι) :
    cell (Aᵀ+A) σ i = outer A σ i * cell (Aᵀ+A) σ i := by
  rw [outer,cell,← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro j _
  split
  · simp
  next h =>
    have he := ha (σ (i,j)) (i,j) h
    simp [he, CharTwo.add_self_eq_zero]

variable [Fintype ι] [DecidableEq ι]

def contribution (A : Square ι β K) (σ : Route ι β) :=
  ∏ i, (cell Aᵀ σ i + cell A σ i + cell (Aᵀ+A) σ i)

theorem reversed (A : Square ι β K) (ha : reciprocal A) (σ : Route ι β) :
    contribution A σ⁻¹ = contribution A σ := by
  have h (τ : Route ι β) : contribution A τ =
      (∏ i, outer A τ i) * ∏ i, (inner Aᵀ τ i + inner A τ i + cell (Aᵀ+A) τ i) := by
    rw [contribution, ← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro i _
    conv_lhs => rw [cellFactor Aᵀ, cellFactor A, outerTranspose A ha, symFactor A ha τ i]
    rw [mul_add, mul_add]
  rw [h, h, outerInverse A ha]
  simp only [innerInverse, transpose_transpose, symCell A ha, add_comm (inner A σ _)]

theorem fixed (A : Square ι β K) (ha : reciprocal A) (σ : Route ι β)
    (hs : σ⁻¹ = σ) : contribution A σ = ∏ p, (Aᵀ+A) (σ p) p := by
  rw [contribution, Fintype.prod_prod_type]
  refine prod_congr rfl ?_
  intro i _
  have he : cell Aᵀ σ i = cell A σ i := by
    rw [cellFactor, cellFactor A, outerTranspose A ha, ← innerInverse, hs]
  rw [he, CharTwo.add_self_eq_zero, zero_add]
  rfl

end Char2Symplectic.Network
