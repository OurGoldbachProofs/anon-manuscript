import AllGenusCasselsTate.Interpolation
import AllGenusCasselsTate.Pfaffian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusCasselsTate

namespace Laurent
open Matrix Polynomial Finset
noncomputable section
variable {K I J α : Type} [Field K] [CharP K 2]

def liftSeries (f : K[X]) : LaurentSeries K :=
  HahnSeries.ofPowerSeries ℤ K (f : PowerSeries K)

omit [CharP K 2] in
lemma read (f : K[X]) (n : ℕ) : (liftSeries f).coeff n = f.coeff n := by
  rw [liftSeries,LaurentSeries.coeff_coe_powerSeries,Polynomial.coeff_coe]

def thin (B : Matrix I I K[X]) : Prop :=
  (∃ u v, B = vecMulVec u v ∧ B.IsSymm) ∨
    (∃ u v, B = vecMulVec u v + vecMulVec v u)

omit [CharP K 2] in
lemma symmetric {B : Matrix I I K[X]} (h : thin B) : B.IsSymm := by
  rcases h with ⟨_,_,_,e⟩|⟨u,v,rfl⟩
  · exact e
  apply Matrix.ext; intro i j
  exact (show u j * v i + v j * u i = u i * v j + v i * u j from by ring)

variable [Fintype I] [DecidableEq I]

lemma choose_bit (A B : Matrix I I K[X]) (s : A.IsSymm) (b : thin B) (z : K) (d : ℕ)
    (nz : (A + C z • B).det.coeff d ≠ 0) :
    ∃ w : K, (w = 0 ∨ w = 1) ∧ (A + C w • B).det.coeff d ≠ 0 := by
  by_cases e : A.det.coeff d = 0
  · refine ⟨1,Or.inr rfl,?_⟩
    rw [map_one,one_smul]
    intro h
    apply nz
    rcases b with ⟨u,v,rfl,_⟩|⟨u,v,rfl⟩
    · rw [Interpolation.one,← map_one (C : K →+* K[X]),← map_sub,coeff_add,
        coeff_C_mul,coeff_C_mul,e,h,mul_zero,mul_zero,add_zero]
    · rw [Interpolation.two _ s,← map_pow,← map_one (C : K →+* K[X]),← map_sub,
        coeff_add,coeff_C_mul,coeff_C_mul,e,h,mul_zero,mul_zero,add_zero]
  exact ⟨0,Or.inl rfl,by simpa using e⟩

def value (A : Matrix I I K[X]) (B : α → Matrix I I K[X]) (S : Finset α) (z : α → K) :=
  A + ∑ i ∈ S, C (z i) • B i

theorem descend (A : Matrix I I K[X]) (B : α → Matrix I I K[X]) (S : Finset α)
    (ha : A.IsSymm) (hb : ∀ i, thin (B i)) (z : α → K) (d : ℕ)
    (nz : (liftSeries (value A B S z).det).coeff d ≠ 0) :
    ∃ w : α → K, (∀ i, w i = 0 ∨ w i = 1) ∧
      (liftSeries (value A B S w).det).coeff d ≠ 0 := by
  classical
  simp only [read,value] at *
  induction S using Finset.induction_on generalizing A with
  | empty => exact ⟨fun _ => 0,fun _ => Or.inl rfl,by simpa using nz⟩
  | @insert i S hi ih =>
    have sym : (A + ∑ j ∈ S, C (z j) • B j).IsSymm := by
      unfold Matrix.IsSymm
      rw [transpose_add,ha.eq,transpose_sum]
      congr 1
      exact sum_congr rfl fun j _ => by rw [transpose_smul,(symmetric (hb j)).eq]
    rw [sum_insert hi,← add_assoc,add_right_comm] at nz
    obtain ⟨u,hu,h⟩ := choose_bit _ _ sym (hb i) _ d nz
    rw [add_right_comm] at h
    have s : (A + C u • B i).IsSymm := by
      unfold IsSymm
      rw [transpose_add,ha.eq,transpose_smul,(symmetric (hb i)).eq]
    obtain ⟨w,hw,hn⟩ := ih _ s h
    refine ⟨Function.update w i u,fun j => ?_,?_⟩
    · by_cases e : j = i
      · simpa [e] using hu
      simpa [e] using hw j
    have eq : ∑ j ∈ S, C (Function.update w i u j) • B j =
        ∑ j ∈ S, C (w j) • B j := by
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    rwa [sum_insert hi,Function.update_self,eq,← add_assoc]

variable [Fintype J] [LinearOrder J]

/-- Coordinates ordered by a nonsingular complement, then the kernel. -/
def normal (P A : Matrix I I K) (B : Matrix I J K) (D : Matrix J J K) :=
  fromBlocks (P.map C + (X : K[X]) • A.map C) ((X : K[X]) • B.map C)
    ((X : K[X]) • Bᵀ.map C) ((X : K[X]) • D.map C)

def divided (P A : Matrix I I K) (B : Matrix I J K) (D : Matrix J J K) :=
  fromBlocks (P.map C + (X : K[X]) • A.map C) ((X : K[X]) • B.map C)
    (Bᵀ.map C) (D.map C)

omit [CharP K 2] in
theorem factor (P A : Matrix I I K) (B : Matrix I J K) (D : Matrix J J K) :
    (normal P A B D).det = X ^ Fintype.card J * (divided P A B D).det := by
  let v : I ⊕ J → K[X] := Sum.elim (fun _ => 1) (fun _ => X)
  have e : normal P A B D = diagonal v * divided P A B D := by
    apply Matrix.ext; intro i j
    rw [diagonal_mul]
    cases i <;> cases j <;> simp [normal,divided,v]
  rw [e,det_mul,det_diagonal,Fintype.prod_sum_type]
  simp [v]

omit [CharP K 2] in
theorem leading (P A : Matrix I I K) (B : Matrix I J K) (D : Matrix J J K) :
    (liftSeries (normal P A B D).det).coeff (Fintype.card J) = P.det * D.det := by
  rw [read,factor,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero]
  change evalRingHom 0 (divided P A B D).det = _
  rw [RingHom.map_det]
  have e : (evalRingHom 0).mapMatrix (divided P A B D) = fromBlocks P 0 Bᵀ D := by
    apply Matrix.ext; intro i j
    cases i <;> cases j <;> simp [divided]
  rw [e,det_fromBlocks_zero₁₂]

omit [CharP K 2] in
theorem vanishing (P A : Matrix I I K) (B : Matrix I J K) (D : Matrix J J K)
    (n : ℕ) (hn : n < Fintype.card J) :
    (liftSeries (normal P A B D).det).coeff n = 0 := by
  rw [read,factor,coeff_X_pow_mul',ite_eq_right (not_le.mpr hn)]

theorem pivot_pf (P A : Matrix I I K) (B : Matrix I J K) (D : Matrix J J K)
    (sym : D.IsSymm) (diag : ∀ i, D i i = 0) :
    (liftSeries (normal P A B D).det).coeff (Fintype.card J) =
      P.det * Matching.pf D ^ 2 := by
  rw [leading,Matching.pf_sq D sym diag]

end
end Laurent

end AllGenusCasselsTate
