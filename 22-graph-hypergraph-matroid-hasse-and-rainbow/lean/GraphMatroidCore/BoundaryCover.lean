import GraphMatroidCore.ParityCovering
import GraphMatroidCore.MatroidParity

namespace GraphMatroid
open Matrix Finset Equiv

variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    (A : Matrix I I Bit) (R : I → I → Finset E)

/-- Matrix of edge and loop availability after activation. -/
def opened (x : E → Bit) : Matrix I I Bit :=
  Matrix.of fun i j => A i j * ∏ e ∈ R i j, x e

def coverings : Finset (Perm I) :=
  (univ.filter fun σ : Perm I => σ⁻¹ = σ).filter fun σ => ∀ i, A (σ i) i = 1

def needs (σ : Perm I) : Finset E :=
  univ.biUnion fun i => R (σ i) i

omit [Fintype I] [DecidableEq I] in
theorem productUnion (u : I → Finset E) (s : Finset I) (x : E → Bit) :
    (∏ i ∈ s, ∏ j ∈ u i, x j) = ∏ j ∈ s.biUnion u, x j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, ih, biUnion_insert, unionBits]

theorem expandCover (x : E → Bit) :
    coverWeight (opened A R x) = ∑ σ ∈ coverings A, ∏ j ∈ needs R σ, x j := by
  unfold coverings coverWeight
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro σ _
  simp only [opened, of_apply, prod_mul_distrib, productUnion, needs]
  split_ifs with h
  · rw [prod_eq_one (f := fun i => A (σ i) i) (fun i _ => h i), one_mul]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [prod_eq_zero (f := fun i => A (σ i) i) (mem_univ i) ((bitCases _).resolve_right hi), zero_mul]

variable {B : Type*} [AddCommGroup B] [DecidableEq B]
    (L : (E → Bit) →+ B) (b : B)

def boundaryDet (x : E → Bit) : Bit :=
  if L x = b then (opened A R x).det else 0

theorem boundaryExpansion (ha : A.IsSymm) (hr : ∀ i j, R i j = R j i) :
    boundaryDet A R L b =
      filteredCount L b (fun σ : ↥(coverings A) => needs R σ.val) := by
  funext x
  have hs : (opened A R x).IsSymm := by
    ext i j
    simp [opened, ha.apply j i, hr j i]
  rw [boundaryDet, detCover _ hs, expandCover, filteredCount]
  congr 1
  exact (sum_attach (coverings A) (fun σ => ∏ j ∈ needs R σ, x j)).symm

theorem boundaryCriterion (ha : A.IsSymm) (hr : ∀ i j, R i j = R j i) :
    (∃ x, L x = b ∧ (opened A R x).det ≠ 0) ↔
      ∃ s, (∑ σ : ↥(coverings A), uniquePin L b (needs R σ.val ∪ s)) ≠ 0 := by
  rw [← parityCriterion L b (fun σ : ↥(coverings A) => needs R σ.val),
    ← boundaryExpansion A R L b ha hr]
  apply exists_congr
  intro x
  by_cases h : L x = b <;> simp [boundaryDet, h]

theorem boundaryMultiplicity (ha : A.IsSymm) (hr : ∀ i j, R i j = R j i)
    (h : ∃ x, L x = b ∧ (opened A R x).det ≠ 0) :
    ∃ σ ∈ coverings A, (∃ x, pin L b (needs R σ) x) ∧
      Nat.card (residual L (needs R σ)) ≤
        Nat.card {x // L x = b ∧ (opened A R x).det ≠ 0} := by
  have hp : (fun x => L x = b ∧ (opened A R x).det ≠ 0) =
      (fun x => filteredCount L b (fun σ : ↥(coverings A) => needs R σ.val) x ≠ 0) := by
    rw [← boundaryExpansion A R L b ha hr]
    funext x
    by_cases e : L x = b <;> simp [boundaryDet, e]
  change ∃ x, (fun y => L y = b ∧ (opened A R y).det ≠ 0) x at h
  rw [hp] at h
  obtain ⟨σ, hs, hc⟩ := feasibleMultiplicity _ _ _ h
  rw [hp]
  exact ⟨σ.val, σ.property, hs, hc⟩

end GraphMatroid
