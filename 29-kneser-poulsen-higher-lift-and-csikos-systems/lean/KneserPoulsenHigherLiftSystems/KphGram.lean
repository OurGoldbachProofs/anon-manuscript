import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

variable {ι : Type*} [Fintype ι]

theorem ker_positive_combo {A B : Matrix ι ι ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    LinearMap.ker (s • A + t • B).mulVecLin =
      LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin := by
  ext x
  simp only [Submodule.mem_inf,LinearMap.mem_ker,Matrix.mulVecLin_apply,
    Matrix.add_mulVec,Matrix.smul_mulVec]
  constructor
  · intro h
    have hq := congrArg (fun v => dotProduct (star x) v) h
    simp only [dotProduct_add,dotProduct_smul,dotProduct_zero,smul_eq_mul] at hq
    have hp := ha.dotProduct_mulVec_nonneg x
    have hr := hb.dotProduct_mulVec_nonneg x
    constructor
    · apply ha.dotProduct_mulVec_zero_iff.mp
      by_contra! he
      linarith only [hq,mul_pos hs (lt_of_le_of_ne hp (Ne.symm he)),mul_nonneg ht.le hr]
    · apply hb.dotProduct_mulVec_zero_iff.mp
      by_contra! he
      linarith only [hq,mul_pos ht (lt_of_le_of_ne hr (Ne.symm he)),mul_nonneg hs.le hp]
  · rintro ⟨h,k⟩
    rw [h,k,smul_zero,smul_zero,add_zero]

theorem rank_positive_combo {A B : Matrix ι ι ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (s • A + t • B).rank = (A+B).rank := by
  have he := ker_positive_combo ha hb zero_lt_one zero_lt_one
  rw [one_smul,one_smul] at he
  have h := (s • A + t • B).mulVecLin.finrank_range_add_finrank_ker
  rw [ker_positive_combo ha hb hs ht,← he] at h
  exact Nat.add_right_cancel (h.trans (A+B).mulVecLin.finrank_range_add_finrank_ker.symm)

/-- Compression by half the difference rank. No definiteness is needed here. -/
theorem twice_rank_sum (A B : Matrix ι ι ℝ) :
    2 * (A+B).rank ≤ A.rank + B.rank + (A-B).rank := by
  let K := LinearMap.ker (A-B).mulVecLin
  let f := A.mulVecLin.comp K.subtype
  have matchAB (x : ι → ℝ) (hx : x ∈ K) : A.mulVec x = B.mulVec x := by
    change (A-B).mulVec x = 0 at hx
    rwa [Matrix.sub_mulVec,sub_eq_zero] at hx
  have hr : LinearMap.range f ≤ A.mulVecLin.range ⊓ B.mulVecLin.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x.val,rfl⟩,⟨x.val,(matchAB x.val x.property).symm⟩⟩
  have hk : Submodule.map K.subtype (LinearMap.ker f) ≤ LinearMap.ker (A+B).mulVecLin := by
    rintro _ ⟨x,hx,rfl⟩
    change A.mulVec x.val = 0 at hx
    change (A+B).mulVec x.val = 0
    rw [Matrix.add_mulVec,← matchAB _ x.property,hx,add_zero]
  have h1 := Submodule.finrank_mono hr
  have h2 := Submodule.finrank_mono hk
  rw [Submodule.finrank_map_subtype_eq] at h2
  have h3 := Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)
  rw [← Matrix.mulVecLin_add] at h3
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq A.mulVecLin.range B.mulVecLin.range
  have h5 := f.finrank_range_add_finrank_ker
  have h6 := (A+B).mulVecLin.finrank_range_add_finrank_ker
  have h7 := (A-B).mulVecLin.finrank_range_add_finrank_ker
  change Module.finrank ℝ (A-B).mulVecLin.range + Module.finrank ℝ K = _ at h7
  unfold Matrix.rank
  omega

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gram_ker (p : ι → E) :
    LinearMap.ker (Matrix.gram ℝ p).mulVecLin = LinearMap.ker (Fintype.linearCombination ℝ p) := by
  ext x
  simp only [LinearMap.mem_ker,Matrix.mulVecLin_apply,Fintype.linearCombination_apply,
    ← (Matrix.posSemidef_gram ℝ p).dotProduct_mulVec_zero_iff,
    Matrix.star_dotProduct_gram_mulVec,real_inner_self_eq_norm_sq]
  simp

theorem gram_rank (p : ι → E) :
    (Matrix.gram ℝ p).rank = Module.finrank ℝ (Submodule.span ℝ (Set.range p)) := by
  have h := (Matrix.gram ℝ p).mulVecLin.finrank_range_add_finrank_ker
  rw [gram_ker] at h
  rw [← Fintype.range_linearCombination]
  exact Nat.add_right_cancel (h.trans
    (Fintype.linearCombination ℝ p).finrank_range_add_finrank_ker.symm)

theorem gram_bound [FiniteDimensional ℝ E] (p : ι → E) :
    (Matrix.gram ℝ p).rank ≤ Module.finrank ℝ E := by
  rw [gram_rank]
  exact Submodule.finrank_le _

theorem compress [FiniteDimensional ℝ E] (p : ι → E) :
    ∃ z : ι → EuclideanSpace ℝ (Fin (Matrix.gram ℝ p).rank),
      Matrix.gram ℝ z = Matrix.gram ℝ p := by
  rw [gram_rank]
  let U := Submodule.span ℝ (Set.range p)
  let v (i : ι) : U := ⟨p i,Submodule.subset_span (Set.mem_range_self i)⟩
  let e := (stdOrthonormalBasis ℝ U).repr
  refine ⟨fun i => e (v i), ?_⟩
  ext i j
  exact e.inner_map_map (v i) (v j)

section
attribute [local instance] Matrix.instPartialOrder Matrix.instNonnegSpectrumClass
  Matrix.instStarOrderedRing

theorem psd_factor {A : Matrix ι ι ℝ} (h : A.PosSemidef) :
    ∃ z : ι → EuclideanSpace ℝ ι, A = Matrix.gram ℝ z := by
  classical
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨fun i => WithLp.toLp 2 (B.col i),?_⟩
  rw [hB,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  rw [Matrix.gram_apply,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,
    dotProduct_comm]
  rfl

end

theorem minimal_factor {A : Matrix ι ι ℝ} (h : A.PosSemidef) :
    ∃ z : ι → EuclideanSpace ℝ (Fin A.rank), Matrix.gram ℝ z = A := by
  obtain ⟨p,rfl⟩ := psd_factor h
  exact compress p

def anchor (o : ι) (p : ι → E) (i : ι) := p i - p o

def polar (o : ι) (D : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (D i o + D j o - D i j)/2

def edm (p : ι → E) (i j : ι) := ‖p i - p j‖^2

omit [Fintype ι] in
theorem polar_edm (o : ι) (p : ι → E) :
    polar o (edm p) = Matrix.gram ℝ (anchor o p) := by
  ext i j
  have h := norm_sub_sq_real (p i - p o) (p j - p o)
  rw [sub_sub_sub_cancel_right] at h
  simp only [polar,Matrix.of_apply,edm,Matrix.gram_apply,anchor]
  linarith only [h]

omit [Fintype ι] in
theorem recover_edm {p : ι → E} {A : Matrix ι ι ℝ} (h : Matrix.gram ℝ p = A) (i j : ι) :
    edm p i j = A i i + A j j - 2*A i j := by
  rw [← h]
  simp only [edm,Matrix.gram_apply,norm_sub_sq_real,real_inner_self_eq_norm_sq]
  ring

/-- Anchored Schoenberg criterion, including the exact minimal dimension. -/
theorem schoenberg (o : ι) (D : ι → ι → ℝ) (h0 : ∀ i, D i i = 0) (n : ℕ) :
    (polar o D).PosSemidef ∧ (polar o D).rank ≤ n ↔
      ∃ (m : ℕ) (_ : m ≤ n) (p : ι → EuclideanSpace ℝ (Fin m)), edm p = D := by
  constructor
  · rintro ⟨h,hb⟩
    obtain ⟨z,hz⟩ := minimal_factor h
    refine ⟨_,hb,z,?_⟩
    funext i j
    rw [recover_edm hz]
    simp only [polar,Matrix.of_apply,h0]
    ring
  · rintro ⟨m,hm,p,rfl⟩
    rw [polar_edm]
    exact ⟨Matrix.posSemidef_gram _ _,(gram_bound _).trans (finrank_euclideanSpace_fin.le.trans hm)⟩

end KneserPoulsenHigherLiftSystems
