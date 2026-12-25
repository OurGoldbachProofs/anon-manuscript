import TwistCompatibility.Genus2.Minors.Schur

noncomputable section
namespace TwistCompatibility.Genus2.Local.PlaneDet
open Matrix Minors
variable {ι R : Type} [CommRing R] [CharP R 2] [Fintype ι] [DecidableEq ι]

abbrev Plane (R : Type) := Matrix (Fin 2) (Fin 2) R

def term (M : Plane R) (z : R) := z • form R 2 + z^2 • M

theorem det_term {M : Plane R} (hm : Mᵀ = M) (hd : M.det = 0) (z : R) :
    (term M z).det = z^2 := by
  have he : M 1 0 = M 0 1 := congrArg (fun B => B 0 1) hm
  simp [det_fin_two,term,form,he] at hd ⊢
  grind

omit [CharP R 2] in
theorem det_one (S : Plane R) : (1 + S).det = 1 + (S 0 0 + S 1 1) + S.det := by
  simp [det_fin_two]
  ring

theorem affine_two {T M : Plane R} (ht : Tᵀ = T) (hm : Mᵀ = M) (hd : M.det = 0) (z : R) :
    (1 + T * term M z).det =
      1 + z^2 * ((1 + T * term M 1).det - 1) := by
  have he : T 1 0 = T 0 1 := congrArg (fun B => B 0 1) ht
  rw [det_one,det_one (T * term M 1),det_mul,det_mul,det_term hm hd,det_term hm hd]
  simp [Matrix.mul_apply,Fin.sum_univ_two,term,form,he]
  grind

def perturb (A : Matrix ι ι R) (C : Matrix (Fin 2) ι R) (M : Plane R) (z : R) :=
  A + Cᵀ * term M z * C

theorem affine_regular (A : Matrix ι ι R) (ha : Aᵀ = A) (hu : IsUnit A.det)
    (C : Matrix (Fin 2) ι R) {M : Plane R} (hm : Mᵀ = M) (hd : M.det = 0) (z : R) :
    (perturb A C M z).det =
      A.det + z^2 * ((perturb A C M 1).det - A.det) := by
  have ht : (C * A⁻¹ * Cᵀ)ᵀ = C * A⁻¹ * Cᵀ := by
    rw [transpose_mul,transpose_mul,transpose_transpose,transpose_nonsing_inv,ha,Matrix.mul_assoc]
  rw [perturb,perturb,det_add_mul _ _ hu,det_add_mul _ _ hu,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,affine_two ht hm hd z]
  ring

omit [CharP R 2] [Fintype ι] [DecidableEq ι] in
theorem map_perturb {S : Type} [CommRing S] (f : R →+* S)
    (A : Matrix ι ι R) (C : Matrix (Fin 2) ι R) (M : Plane R) (z : R) :
    (perturb A C M z).map f = perturb (A.map f) (C.map f) (M.map f) (f z) := by
  have hf : (form R 2).map f = form S 2 := by ext i j; simp [form,apply_ite f]
  simp only [perturb,term,Matrix.map_add f (map_add f),Matrix.map_mul,
    map_scaled,transpose_map,hf,map_pow]

open Polynomial in
/-- The diagonal shift permits a singular symmetric background, including
the empty matrix. The coefficient is read from the two actual endpoints. -/
theorem affine [IsDomain R] (A : Matrix ι ι R) (ha : Aᵀ = A)
    (C₀ : Matrix (Fin 2) ι R) {M : Plane R} (hm : Mᵀ = M) (hd : M.det = 0) (z : R) :
    (perturb A C₀ M z).det = A.det + z^2 * ((perturb A C₀ M 1).det - A.det) := by
  let B : Matrix ι ι R[X] := (X : R[X]) • 1 + A.map C
  have hb : Bᵀ = B := by
    unfold B
    rw [transpose_add,transpose_smul,transpose_one,← transpose_map,ha]
  have hn : B.det ≠ 0 := by
    have he : B.det.leadingCoeff = 1 := leadingCoeff_det_X_one_add_C A
    intro h
    simp [h] at he
  let g := algebraMap R[X] (FractionRing R[X])
  have hi : Function.Injective g := IsFractionRing.injective _ _
  have hu : IsUnit (B.map g).det := by
    rw [← map_det',isUnit_iff_ne_zero,map_ne_zero_iff g hi]
    exact hn
  have H : (perturb B (C₀.map C) (M.map C) (C z)).det =
      B.det + C z ^ 2 * ((perturb B (C₀.map C) (M.map C) 1).det - B.det) := by
    apply hi
    simp only [map_det',map_add,map_sub,map_mul,map_pow,map_perturb,map_one]
    refine affine_regular _ (by rw [← transpose_map,hb]) hu _ ?_ ?_ _
    · rw [← transpose_map,← transpose_map,hm]
    · rw [← map_det',← map_det',hd,map_zero,map_zero]
  let f : R[X] →+* R := evalRingHom 0
  have hf (a : R) : f (C a) = a := eval_C
  have hC : (C₀.map C).map f = C₀ := by ext i j; exact hf _
  have hM : (M.map C).map f = M := by ext i j; exact hf _
  have hB : B.map f = A := by
    unfold B
    rw [Matrix.map_add f (map_add f),map_scaled,show f X = 0 from eval_X,zero_smul,zero_add]
    ext i j
    exact hf _
  have hh := congrArg f H
  simp only [map_det',map_add,map_sub,map_mul,map_pow,map_perturb,map_one,hf,hC,hM,hB] at hh
  exact hh

variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [CharP R 2] in
theorem projection [IsDomain R] (C : Matrix (Fin 2) κ R) (D : Matrix κ (Fin 2) R)
    (h : C * D = 1) :
    (D*C)^2 = D*C ∧ (D*C).rank = 2 := by
  constructor
  · rw [sq,Matrix.mul_assoc,← Matrix.mul_assoc C D,h,Matrix.one_mul]
  have he : C * (D*C) * D = 1 := by rw [← Matrix.mul_assoc,h,Matrix.one_mul,h]
  have ho := (rank_mul_le_left (C*(D*C)) D).trans (rank_mul_le_right C (D*C))
  rw [he,rank_one,Fintype.card_fin] at ho
  exact le_antisymm ((rank_mul_le_left D C).trans
    ((rank_le_card_width D).trans_eq (Fintype.card_fin 2))) ho

omit [CharP R 2] in
theorem lift_nil (C : Matrix (Fin 2) κ R) (D : Matrix κ (Fin 2) R)
    (h : C * D = 1) {N : Plane R} (hn : N^2 = 0) :
    (D*N*C)^2 = 0 := by
  rw [sq,Matrix.mul_assoc,← Matrix.mul_assoc C,← Matrix.mul_assoc C D,h,Matrix.one_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc D N,← sq,hn,Matrix.mul_zero,Matrix.zero_mul]

omit [DecidableEq κ] in
/-- D embeds a symplectic plane and C is its adjoint retraction. Coordinates
for any list of vectors are the columns of U. J lowers the output index. -/
theorem projected [IsDomain R] (J : Matrix κ κ R) (C : Matrix (Fin 2) κ R)
    (D : Matrix κ (Fin 2) R) (hadj : J*D = Cᵀ*form R 2) (N : Plane R)
    (hn : N^2 = 0) (hs : (form R 2 * N)ᵀ = form R 2 * N)
    (U : Matrix κ ι R) (A : Matrix ι ι R) (ha : Aᵀ = A) (z : R) :
    let H := fun t : R => A + Uᵀ * J * (t • (D*C) + t^2 • (D*N*C)) * U
    (H z).det = A.det + z^2 * ((H 1).det - A.det) := by
  have hd : (form R 2 * N).det = 0 := by
    have h := congrArg Matrix.det hn
    rw [det_pow,det_zero] at h
    rw [det_mul,sq_eq_zero_iff.mp h,mul_zero]
  have he (t : R) : A + Uᵀ * J * (t • (D*C) + t^2 • (D*N*C)) * U =
      perturb A (C*U) (form R 2 * N) t := by
    simp only [perturb,term,transpose_mul,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc]
    simp only [Matrix.mul_assoc Uᵀ J D,hadj,Matrix.mul_assoc]
  dsimp only
  rw [he,he]
  exact affine A ha _ hs hd z

end TwistCompatibility.Genus2.Local.PlaneDet
