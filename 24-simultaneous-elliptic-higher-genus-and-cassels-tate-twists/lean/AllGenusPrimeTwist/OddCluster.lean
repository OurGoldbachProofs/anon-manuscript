import AllGenusPrimeTwist.QuadraticPencil

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Linear algebra of the local valuation matrix. -/
namespace AllGenusPrimeTwist.Cluster
open Matrix
variable {K ι : Type} [Field K] [CharP K 2] [Fintype ι] [DecidableEq ι]
abbrev Op (ι K : Type) := Matrix ι ι K

theorem square (A B : Op ι K) (h : Commute A B) :
    (A + B)*(A + B) = A*A + B*B := by
  rw [add_mul,mul_add,mul_add,h.eq,add_assoc,← add_assoc (B*A)]
  have hz : B*A+B*A = 0 := by ext; exact CharTwo.add_self_eq_zero _
  rw [hz,zero_add]

theorem square_sum {σ : Type} (s : Finset σ) (C : σ → Op ι K)
    (h : ∀ i j, Commute (C i) (C j)) :
    (∑ i ∈ s, C i) * (∑ i ∈ s, C i) = ∑ i ∈ s, C i * C i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hc : Commute (C a) (∑ i ∈ s, C i) := by
      change C a * _ = _ * C a
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => (h a i).eq)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, square _ _ hc, ih]

theorem fourth {σ : Type} (s : Finset σ) (C : σ → Op ι K)
    (h : ∀ i j, Commute (C i) (C j))
    (kind : ∀ i, C i * C i = C i ∨ C i * C i = 0) :
    let A := ∑ i ∈ s, C i
    (A*A)*(A*A) = A*A := by
  intro A
  have h' : ∀ i j, Commute (C i*C i) (C j*C j) :=
    fun i j => ((h i j).mul_left (h i j)).mul_right ((h i j).mul_left (h i j))
  dsimp only [A]
  rw [square_sum s C h, square_sum s _ h']
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases kind i with hi | hi <;> simp only [hi, mul_zero]

theorem full (A : Op ι K) (h : (A*A)*(A*A) = A*A) (hu : IsUnit A) :
    A*A = 1 ∧ (1+A)*(1+A) = 0 := by
  have e : A*A = 1 := (hu.mul hu).mul_right_cancel (by rwa [one_mul])
  refine ⟨e,?_⟩
  rw [square _ _ (Commute.one_left _), e, one_mul]
  ext
  exact CharTwo.add_self_eq_zero _

omit [CharP K 2] in
theorem full_projection (A : Op ι K) (hA : A.IsSymm) (E : Set (ι → K))
    (eig : ∀ e ∈ E, A *ᵥ e = e ∨ A *ᵥ e = 0)
    (iso : ∀ x ∈ E, ∀ y ∈ E, dotProduct x y = 0)
    (span : ∀ x, ∃ a b, b ∈ E ∧ x = A *ᵥ a + b) :
    ∀ x, ∃ a, x = A *ᵥ a := by
  intro x
  obtain ⟨a,b,hb,rfl⟩ := span x
  rcases eig b hb with h | h
  · exact ⟨a+b, by rw [mulVec_add,h]⟩
  have hz : b = 0 := by
    ext i
    obtain ⟨v,w,hw,e⟩ := span (Pi.single i 1)
    have hb' : dotProduct b (Pi.single i 1) = 0 := by
      rw [e,dotProduct_add,iso _ hb _ hw, ← dotProduct_transpose_mulVec A,hA,h]
      simp
    simpa using hb'
  exact ⟨a, by rw [hz,add_zero]⟩

end AllGenusPrimeTwist.Cluster
