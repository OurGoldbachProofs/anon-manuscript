module
public import LehmerHedgehogAndHankelSystems.LhhHankel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open Finset PowerSeries

variable {R : Type*} [CommRing R]

/-- A square minor with row and column indices selected independently. -/
noncomputable def hankelMinor {ι : Type*} (u v : ι → ℕ) (f : PowerSeries R) :
    Matrix ι ι R :=
  Matrix.of fun i j => coeff (u i + v j) f

noncomputable def shiftedHankel (N s : ℕ) (f : PowerSeries R) :
    Matrix (Fin (N+1)) (Fin (N+1)) R :=
  hankelMinor (fun i => i.val + s) Fin.val f

theorem shiftedHankel_zero (N : ℕ) (f : PowerSeries R) :
    shiftedHankel N 0 f = hankel N f := rfl

theorem hankelMinor_rescale {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℕ) (f : PowerSeries R) (c : R) :
    (hankelMinor u v (rescale c f)).det =
      c ^ ((∑ i, u i) + ∑ j, v j) * (hankelMinor u v f).det := by
  have he : hankelMinor u v (rescale c f) =
      Matrix.diagonal (fun i => c ^ u i) * hankelMinor u v f *
        Matrix.diagonal (fun j => c ^ v j) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [hankelMinor, Matrix.of_apply, coeff_rescale, pow_add]
    ring
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, pow_add, mul_right_comm]

theorem shiftedHankel_rescale (N s : ℕ) (f : PowerSeries R) (c : R) :
    (shiftedHankel N s (rescale c f)).det =
      c ^ ((N+1)*(N+s)) * (shiftedHankel N s f).det := by
  have he : (∑ i : Fin (N+1), (i.val + s)) + (∑ i : Fin (N+1), i.val) = (N+1)*(N+s) := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      Fin.sum_univ_eq_sum_range (fun i => i) (N+1)]
    have h := sum_range_id_mul_two (N+1)
    rw [Nat.add_sub_cancel] at h
    rw [Nat.mul_add, ← h]
    omega
  unfold shiftedHankel
  rw [hankelMinor_rescale, he]

theorem hankel_rescale (N : ℕ) (f : PowerSeries R) (c : R) :
    (hankel N (rescale c f)).det = c ^ ((N+1)*N) * (hankel N f).det :=
  shiftedHankel_rescale N 0 f c

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem shiftedHankel_valuation {N s : ℕ} {f : PowerSeries ℚ} {c : ℚ}
    (hc : c ≠ 0) (hd : (shiftedHankel N s f).det ≠ 0) :
    padicValRat p (shiftedHankel N s (rescale c f)).det =
      ↑((N+1)*(N+s)) * padicValRat p c + padicValRat p (shiftedHankel N s f).det := by
  rw [shiftedHankel_rescale, padicValRat.mul (pow_ne_zero _ hc) hd, padicValRat.pow]

/-- Clearing a rational determinant by a power of p preserves its two-place sum. -/
theorem hankel_local_balance {d : ℚ} (hd : d ≠ 0) (k : ℕ) :
    Real.log |(((p : ℚ)^k * d : ℚ) : ℝ)| -
        (padicValRat p ((p : ℚ)^k * d) : ℝ) * Real.log p =
      Real.log |(d : ℝ)| - (padicValRat p d : ℝ) * Real.log p := by
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpr : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [padicValRat.mul (pow_ne_zero _ hpq) hd, padicValRat.pow, padicValRat.self hp.out.one_lt,
    Real.log_abs, Real.log_abs, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
    Real.log_mul (pow_ne_zero _ hpr) (Rat.cast_ne_zero.mpr hd), Real.log_pow]
  push_cast
  ring

theorem shiftedHankel_balance {N s : ℕ} {f : PowerSeries ℚ}
    (hd : (shiftedHankel N s f).det ≠ 0) (k : ℕ) :
    let d := (shiftedHankel N s f).det
    let D := (shiftedHankel N s (rescale ((p : ℚ)^k) f)).det
    Real.log |(D : ℝ)| - (padicValRat p D : ℝ) * Real.log p =
      Real.log |(d : ℝ)| - (padicValRat p d : ℝ) * Real.log p := by
  dsimp only
  rw [shiftedHankel_rescale, ← pow_mul]
  exact hankel_local_balance hd _

#print axioms shiftedHankel_zero
#print axioms hankelMinor_rescale
#print axioms shiftedHankel_rescale
#print axioms hankel_rescale
#print axioms shiftedHankel_valuation
#print axioms hankel_local_balance
#print axioms shiftedHankel_balance

end LehmerHedgehogAndHankelSystems
