import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey

namespace Interpolation
open Matrix Finset
variable {R I : Type} [CommRing R] [Fintype I] [DecidableEq I]

def shift (A : Matrix I I R) (u v : I → R) (s : Finset I) (t : R) : Matrix I I R :=
  of fun i j => A i j + if i ∈ s then (t*u i)*v j else 0

omit [Fintype I] in
lemma add_row (A : Matrix I I R) (u v : I → R) (s : Finset I) (t : R)
    (i : I) (hi : i ∉ s) :
    shift A u v (insert i s) t = (shift A u v s t).updateRow i
      (shift A u v s t i + (t*u i) • v) := by
  ext j k
  by_cases h : j = i
  · subst j
    rw [updateRow_self]
    simp [shift,hi]
  rw [updateRow_ne h]
  simp [shift,h]

lemma frozen (A : Matrix I I R) (u v : I → R) (s : Finset I) (t : R)
    (i : I) (hi : i ∉ s) :
    ((shift A u v s t).updateRow i v).det = (A.updateRow i v).det := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show shift A u v ∅ t = A by ext; simp [shift]]
  | @insert j s hj ih =>
    have ne : i ≠ j := fun h => hi (h.symm ▸ mem_insert_self j s)
    have h : i ∉ s := fun e => hi (mem_insert_of_mem e)
    let M := (shift A u v s t).updateRow i v
    have e : (shift A u v (insert j s) t).updateRow i v =
        M.updateRow j (M j + (t*u j) • v) := by
      rw [add_row _ _ _ _ _ _ hj]
      ext k l
      by_cases a : k = j
      · subst k
        simp only [M,updateRow_ne ne.symm,updateRow_self]
      rw [updateRow_ne a]
      by_cases b : k = i
      · subst k
        simp only [M,updateRow_self]
      simp only [M,updateRow_ne a,updateRow_ne b]
    have z : (M.updateRow j v).det = 0 := det_zero_of_row_eq ne (by
      rw [updateRow_ne ne, updateRow_self]
      exact updateRow_self)
    rw [e,det_updateRow_add,det_updateRow_smul,updateRow_eq_self,z,mul_zero,add_zero]
    exact ih h

lemma expansion (A : Matrix I I R) (u v : I → R) (s : Finset I) (t : R) :
    (shift A u v s t).det =
      A.det + t * ∑ i ∈ s, u i * (A.updateRow i v).det := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show shift A u v ∅ t = A by ext; simp [shift]]
    simp
  | @insert i s hi ih =>
    rw [add_row _ _ _ _ _ _ hi,det_updateRow_add,det_updateRow_smul,updateRow_eq_self,
      ih,frozen _ _ _ _ _ _ hi,sum_insert hi]
    ring

theorem one (A : Matrix I I R) (u v : I → R) (t : R) :
    (A + t • vecMulVec u v).det =
      (1-t)*A.det + t*(A + vecMulVec u v).det := by
  have e (a : R) : A + a • vecMulVec u v = shift A u v univ a := by
    ext
    simp [shift,vecMulVec,mul_assoc]
  have h : (A + vecMulVec u v).det =
      A.det + 1 * ∑ i, u i * (A.updateRow i v).det := by
    rw [← expansion A u v univ 1, ← e, one_smul]
  rw [h,e,expansion]
  ring

end Interpolation

namespace Laurent
open Matrix Polynomial Finset
noncomputable section
variable {K I α : Type} [Field K] [Fintype I] [DecidableEq I]

def read (f : K[X]) (n : ℕ) : K :=
  ((HahnSeries.ofPowerSeries ℤ K) (f : PowerSeries K)).coeff n

theorem coefficient (f : K[X]) (n : ℕ) : read f n = f.coeff n := by
  rw [read,LaurentSeries.coeff_coe_powerSeries,Polynomial.coeff_coe]

/-- No symmetry assumption on the undeformed block or the two factors. -/
theorem affine (A : Matrix I I K[X]) (u v : I → K[X]) (z : K) (n : ℕ) :
    read (A + C z • vecMulVec u v).det n =
      (1-z)*read A.det n + z*read (A + vecMulVec u v).det n := by
  simp only [coefficient]
  rw [Interpolation.one,← map_one (C : K →+* K[X]),← map_sub,
    coeff_add,coeff_C_mul,coeff_C_mul]

def family (A : Matrix I I K[X]) (u v : α → I → K[X]) (s : Finset α) (z : α → K) :=
  A + ∑ i ∈ s, C (z i) • vecMulVec (u i) (v i)

theorem binary (A : Matrix I I K[X]) (u v : α → I → K[X]) (s : Finset α)
    (z : α → K) (n : ℕ) (h : read (family A u v s z).det n ≠ 0) :
    ∃ w : α → K, (∀ i, w i = 0 ∨ w i = 1) ∧ read (family A u v s w).det n ≠ 0 := by
  classical
  unfold family at *
  induction s using Finset.induction_on generalizing A with
  | empty => exact ⟨fun _ => 0,fun _ => Or.inl rfl,by simpa using h⟩
  | @insert i s hi ih =>
    rw [sum_insert hi,← add_assoc,add_right_comm,affine] at h
    have choose : ∃ b : K, (b = 0 ∨ b = 1) ∧
        read (A + C b • vecMulVec (u i) (v i) +
          ∑ j ∈ s, C (z j) • vecMulVec (u j) (v j)).det n ≠ 0 := by
      by_cases e : read (A + ∑ j ∈ s, C (z j) • vecMulVec (u j) (v j)).det n = 0
      · refine ⟨1,Or.inr rfl,?_⟩
        rw [map_one,one_smul,add_right_comm]
        intro g
        simp [e,g] at h
      exact ⟨0,Or.inl rfl,by simpa using e⟩
    obtain ⟨b,hb,hg⟩ := choose
    obtain ⟨w,hw,gw⟩ := ih _ hg
    refine ⟨Function.update w i b,fun j => ?_,?_⟩
    · by_cases e : j = i
      · simpa [e] using hb
      simpa [Function.update_of_ne e] using hw j
    have eq : ∑ j ∈ s, C (Function.update w i b j) • vecMulVec (u j) (v j) =
        ∑ j ∈ s, C (w j) • vecMulVec (u j) (v j) :=
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    rwa [sum_insert hi,Function.update_self,eq,← add_assoc]

/-- The coupled parameter moves two rank-one directions at once. -/
theorem quadratic (A : Matrix I I K[X]) (u v w t : I → K[X]) (z : K) (n : ℕ) :
    read (A + C z • (vecMulVec u v + vecMulVec w t)).det n =
    (1-z)^2 * read A.det n +
      z*(1-z)*(read (A + vecMulVec u v).det n + read (A + vecMulVec w t).det n) +
      z^2 * read (A + vecMulVec w t + vecMulVec u v).det n := by
  rw [smul_add,← add_assoc,affine,affine,
    add_right_comm A (C z • vecMulVec u v),affine]
  ring

theorem three_points (a b c z : K) (odd : (2:K) ≠ 0)
    (h : (1-z)^2*a + z*(1-z)*b + z^2*c ≠ 0) :
    ∃ x : K, (x = 0 ∨ x = 1 ∨ x = -1) ∧ (1-x)^2*a + x*(1-x)*b + x^2*c ≠ 0 := by
  by_cases ha : a = 0
  · by_cases hc : c = 0
    · subst a c
      have hb : b ≠ 0 := by intro g; simp [g] at h
      refine ⟨-1,Or.inr (Or.inr rfl),?_⟩
      ring_nf
      exact neg_ne_zero.mpr (mul_ne_zero hb odd)
    exact ⟨1,Or.inr (Or.inl rfl),by simpa using hc⟩
  exact ⟨0,Or.inl rfl,by simpa using ha⟩

theorem odd_cross (A : Matrix I I K[X]) (u v w t : I → K[X]) (z : K) (n : ℕ)
    (odd : (2:K) ≠ 0)
    (h : read (A + C z • (vecMulVec u v + vecMulVec w t)).det n ≠ 0) :
    ∃ x : K, (x = 0 ∨ x = 1 ∨ x = -1) ∧
      read (A + C x • (vecMulVec u v + vecMulVec w t)).det n ≠ 0 := by
  simp only [quadratic] at h ⊢
  exact three_points _ _ _ z odd h

theorem cross_wall (z : K) :
    (!![0,z; z-1,0] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 ↔ z ≠ 0 ∧ z ≠ 1 := by
  simp [det_fin_two,sub_eq_zero]

theorem field_wall (z : ZMod 3) : z*(z-1)*(z+1) = 0 := by
  revert z
  decide

end
end Laurent
end GaloisEmbeddingAndMassey
