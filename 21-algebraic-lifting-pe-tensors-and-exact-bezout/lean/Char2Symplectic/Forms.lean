import Char2Symplectic.Reductions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.PosOneInThreeSat
open Matrix
variable {F I : Type} [Field F]

def alternating (M : Matrix I I F) : Matrix (I ⊕ I) (I ⊕ I) F :=
  fromBlocks 0 M (-Mᵀ) 0

def Alternates (M : Matrix I I F) := Mᵀ = -M ∧ ∀ i, M i i = 0

theorem altForm (M : Matrix I I F) : Alternates (alternating M) := by
  constructor
  · simp [alternating,fromBlocks_transpose,fromBlocks_neg]
  · rintro (i|i) <;> rfl

def double (I F : Type) [Field F] :
    Matrix I I F →ₗ[F] Matrix (I ⊕ I) (I ⊕ I) F where
  toFun := alternating
  map_add' := by
    intro M N
    simp only [alternating,fromBlocks_add,transpose_add,neg_add,add_zero]
  map_smul' := by
    intro a M
    simp [alternating,fromBlocks_smul]

variable [Fintype I]

theorem altBound (M : Matrix I I F) (s : Finset I)
    (h : ∀ i, i ∉ s → ∀ j, M i j = 0) :
    (alternating M).rank ≤ 2*s.card := by
  classical
  let P : Matrix I (↥s) F := Matrix.of fun i a => if (a : I) = i then 1 else 0
  let Q := M.submatrix (Subtype.val : ↥s → I) id
  have he : P * Q = M := by
    ext i j
    simp only [P,Q,Matrix.mul_apply,Matrix.of_apply,Matrix.submatrix_apply,id_eq]
    by_cases hi : i ∈ s
    · rw [Fintype.sum_eq_single (⟨i,hi⟩ : ↥s)
        fun a ha => by rw [ite_eq_right fun e => ha (Subtype.ext e),zero_mul],
        ite_eq_left rfl,one_mul]
    · simp [h i hi,show ∀ a : ↥s, (a : I) ≠ i from fun a e => hi (e ▸ a.property)]
  let U := fromBlocks P (0 : Matrix I (↥s) F) (0 : Matrix I (↥s) F) (-Qᵀ)
  let W := fromBlocks (0 : Matrix (↥s) I F) Q Pᵀ (0 : Matrix (↥s) I F)
  have hu : U * W = alternating M := by
    simp [U,W,fromBlocks_multiply,alternating,← transpose_mul,he]
  rw [← hu]
  refine (rank_mul_le_left _ _).trans (U.rank_le_card_width.trans ?_)
  simp [two_mul]

variable [DecidableEq I]

theorem altGood (M : Matrix I I F) : (alternating M).det ≠ 0 ↔ M.det ≠ 0 := by
  let S : Matrix (I ⊕ I) (I ⊕ I) F := fromBlocks 0 1 1 0
  have hs : S * S = 1 := by simp [S,fromBlocks_multiply,fromBlocks_one]
  have hn := det_ne_zero_of_left_inverse hs
  have he : alternating M * S = fromBlocks M 0 0 (-Mᵀ) := by
    simp [alternating,S,fromBlocks_multiply]
  have e := congrArg Matrix.det he
  rw [det_mul,det_fromBlocks_zero₂₁] at e
  have eq : (alternating M).det * S.det ≠ 0 ↔ M.det ≠ 0 := by
    rw [e]
    simp [det_neg]
  simpa only [mul_ne_zero_iff, and_iff_left hn] using eq

variable {m c : ℕ} [Fintype F] [DecidableEq F] (φ : Formula m c)

set_option synthInstance.maxSize 512 in
theorem alternatingReduction :
    let M := general φ F
    Alternates (alternating (M 0)) ∧
    (∀ v, Alternates (alternating (coeff M v)) ∧
      (alternating (coeff M v)).rank ≤ 2 * Fintype.card F) ∧
    ((∃ x : V c → F, (alternating (M 0) + ∑ v, x v • alternating (coeff M v)).det ≠ 0)
      ↔ Satisfiable φ) := by
  let M := general φ F
  refine ⟨altForm _, fun v => ⟨altForm _,?_⟩, ?_⟩
  · obtain ⟨s,hs,he⟩ := generalThin (F := F) φ v
    exact (altBound _ _ he).trans (Nat.mul_le_mul_left _ hs)
  · have eq (x : V c → F) :
        alternating (M 0 + ∑ v, x v • coeff M v) =
        alternating (M 0) + ∑ v, x v • alternating (coeff M v) := by
      exact (map_add (double _ F) _ _).trans (by rw [map_sum]; simp only [map_smul]; rfl)
    rw [← (generalReduction (F := F) φ).2]
    apply exists_congr
    intro x
    rw [← eq,altGood]

variable {K : Type} [Field K] (f : F →+* K)

theorem hermitianReduction (σ : K →+* K) (hf : ∀ a, σ (f a) = f a) :
    let M := symmetric φ F
    let A := f.mapMatrix (M 0)
    let B := fun v => f.mapMatrix (coeff M v)
    (∀ i j, σ (A i j) = A j i) ∧
    (∀ v, (∀ i j, σ (B v i j) = B v j i) ∧ (B v).rank ≤ Fintype.card F + 1) ∧
    ((∃ x : V c → F, (A + ∑ v, f (x v) • B v).det ≠ 0) ↔ Satisfiable φ) := by
  let M := symmetric φ F
  obtain ⟨ha,_,hb,ht⟩ := symmetricReduction (F := F) φ
  have fix {J : Type} [Fintype J] [DecidableEq J] (D : Matrix J J F) (h : Dᵀ = D)
      (i j : J) : σ (f.mapMatrix D i j) = f.mapMatrix D j i := by
    change σ (f (D i j)) = f (D j i)
    rw [hf,show D j i = D i j from congrFun (congrFun h i) j]
  refine ⟨fix _ ha,fun v => ⟨fix _ (hb v).1,?_⟩,?_⟩
  · rw [Transfer.map_rank _ _ (hb v).1]
    exact (hb v).2
  · rw [← ht]
    apply exists_congr
    intro x
    have eq : f.mapMatrix (M 0 + ∑ v, x v • coeff M v) =
        f.mapMatrix (M 0) + ∑ v, f (x v) • f.mapMatrix (coeff M v) := by
      rw [map_add,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ext a b
      simp
    rw [← eq,← RingHom.map_det,map_ne_zero_iff f f.injective]

end Char2Symplectic.PosOneInThreeSat
