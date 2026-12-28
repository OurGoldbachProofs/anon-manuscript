import KneserPoulsenHigherLiftSystems.KphGram

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

def joint (o : ι) (p q : ι → E) :=
  (polar o (edm p) + polar o (edm q)).rank

def defect (o : ι) (p q : ι → E) :=
  (polar o (edm p) - polar o (edm q)).rank

theorem dimension_bound [FiniteDimensional ℝ E] (o : ι) (p q : ι → E) :
    2 * joint o p q ≤ 2 * Module.finrank ℝ E + defect o p q := by
  unfold joint defect
  rw [polar_edm,polar_edm]
  have h := twice_rank_sum (Matrix.gram ℝ (anchor o p)) (Matrix.gram ℝ (anchor o q))
  exact h.trans (Nat.add_le_add_right
    ((Nat.add_le_add (gram_bound _) (gram_bound _)).trans (two_mul _).ge) _)

def mixTable (p q : ι → E) (t : ℝ) (i j : ι) :=
  (1-t) * edm p i j + t * edm q i j

omit [Fintype ι] [InnerProductSpace ℝ E] in
theorem polar_mix (o : ι) (p q : ι → E) (t : ℝ) :
    polar o (mixTable p q t) =
      (1-t) • polar o (edm p) + t • polar o (edm q) := by
  ext i j
  simp only [polar,mixTable,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem exact_dimension (o : ι) (p q : ι → E) {t : ℝ} (ht : 0 < t) (hu : t < 1)
    (n : ℕ) : joint o p q ≤ n ↔
      ∃ (m : ℕ) (_ : m ≤ n) (z : ι → EuclideanSpace ℝ (Fin m)), edm z = mixTable p q t := by
  have diag (i : ι) : mixTable p q t i i = 0 := by simp [mixTable,edm]
  rw [← schoenberg o _ diag n,polar_mix]
  unfold joint
  rw [polar_edm,polar_edm]
  have ha := Matrix.posSemidef_gram ℝ (anchor o p)
  have hb := Matrix.posSemidef_gram ℝ (anchor o q)
  have hs := sub_pos.mpr hu
  rw [rank_positive_combo ha hb hs ht,and_iff_right ((ha.smul hs.le).add (hb.smul ht.le))]

theorem defect_lift [FiniteDimensional ℝ E] (o : ι) (p q : ι → E)
    {k : ℕ} (hk : defect o p q ≤ 2*k+1) {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    ∃ (m : ℕ) (_ : m ≤ Module.finrank ℝ E + k)
      (z : ι → EuclideanSpace ℝ (Fin m)), edm z = mixTable p q t := by
  apply (exact_dimension o p q ht hu _).mp
  have h := dimension_bound o p q
  omega

/-- Interval Gram matrices for a prescribed power-center witness. -/
def boxPSD (U L : ι → ι → ℝ) (w : ι → ℝ) (A : Matrix ι ι ℝ) : Prop :=
  A.PosSemidef ∧ (∀ i, A i i = w i) ∧
    ∀ i j, w i + w j - U i j ≤ 2*A i j ∧ 2*A i j ≤ w i + w j - L i j

theorem separator_iff (U L : ι → ι → ℝ) (w : ι → ℝ) (n : ℕ) :
    (∃ A, boxPSD U L w A ∧ A.rank ≤ n) ↔
    ∃ (m : ℕ) (_ : m ≤ n) (z : ι → EuclideanSpace ℝ (Fin m)),
      (∀ i, ‖z i‖^2 = w i) ∧ ∀ i j, L i j ≤ edm z i j ∧ edm z i j ≤ U i j := by
  constructor
  · rintro ⟨A,⟨ha,hd,hb⟩,hn⟩
    obtain ⟨z,hz⟩ := minimal_factor ha
    refine ⟨_,hn,z,?_,?_⟩
    · intro i
      rw [← real_inner_self_eq_norm_sq,← Matrix.gram_apply,hz,hd]
    · intro i j
      rw [recover_edm hz,hd,hd]
      constructor <;> linarith only [hb i j]
  · rintro ⟨m,hm,z,hd,hb⟩
    refine ⟨Matrix.gram ℝ z,⟨Matrix.posSemidef_gram _ _,?_,?_⟩,
      (gram_bound z).trans (finrank_euclideanSpace_fin.le.trans hm)⟩
    · intro i
      rw [Matrix.gram_apply,real_inner_self_eq_norm_sq,hd]
    · intro i j
      have h := hb i j
      simp only [edm,norm_sub_sq_real,hd] at h
      rw [Matrix.gram_apply]
      constructor <;> linarith only [h]

end KneserPoulsenHigherLiftSystems
