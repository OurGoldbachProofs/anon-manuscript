import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Skew


variable {R V : Type} [CommRing R] {m : ℕ}

def elementary (R : Type) [CommRing R] : Matrix Bool Bool R :=
  Matrix.of fun b c => if b = c then 0 else if b then -1 else 1

def standard (R : Type) [CommRing R] (m : ℕ) : Matrix (Slots m) (Slots m) R :=
  (Matrix.blockDiagonal (fun _ : Fin m => elementary R)).submatrix
    (Equiv.prodComm (Fin m) Bool) (Equiv.prodComm (Fin m) Bool)

theorem std_apply (i j : Fin m) (b c : Bool) :
    standard R m (i,b) (j,c) = if i = j then elementary R b c else 0 := rfl

theorem elementary_det : (elementary R).det = 1 := by
  rw [← Matrix.det_submatrix_equiv_self finTwoEquiv, Matrix.det_fin_two]
  change 0 * 0 - (1 : R) * (-1) = 1
  ring

theorem standard_det : (standard R m).det = 1 := by
  rw [standard, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  simp only [elementary_det, Finset.prod_const_one]

def coords (X Y : Fin m → V → R) : Matrix (Slots m) V R :=
  Matrix.of fun ib x => if ib.2 then Y ib.1 x else X ib.1 x

theorem std_coords (X Y : Fin m → V → R) (i : Fin m) (b : Bool) (x : V) :
    (standard R m * coords X Y) (i,b) x = if b then -X i x else Y i x := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  cases b <;> simp [std_apply, elementary, coords]

theorem std_congr (X Y : Fin m → V → R) (x y : V) :
    ((coords X Y).transpose * (standard R m * coords X Y)) x y =
      ∑ i, (X i x * Y i y - Y i x * X i y) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, Matrix.transpose_apply, Matrix.transpose_apply, std_coords, std_coords]
  simp only [coords, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte]
  ring

variable [IsDomain R]

theorem normal_form {A : Matrix (Slots m) (Slots m) R} (ha : Alternating A) :
    ∃ (k : R) (P : Matrix (Slots m) (Slots m) R), k ≠ 0 ∧
      k • A = P.transpose * (standard R m * P) := by
  obtain ⟨k,X,Y,hk,he⟩ := decompose A ha m Finset.univ (by simp) (by simp [Slots, mul_comm])
  refine ⟨k, coords X Y, hk, ?_⟩
  ext x y
  rw [Matrix.smul_apply, smul_eq_mul, std_congr, he]

end Lec.Skew

