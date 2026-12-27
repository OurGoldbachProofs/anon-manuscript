import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open Matrix
def lattice (d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![2,0;0,2*d^2]

def inclusion (d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1,0;0,d]

theorem latticeDet (d : ℤ) : (lattice d).det = 4*d^2 := by
  simp [lattice, Matrix.det_fin_two]
  ring

theorem realizesIndex (d : ℤ) :
    (inclusion d)ᵀ * lattice 1 * inclusion d = lattice d ∧ (inclusion d).det = d := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [inclusion,lattice,Matrix.mul_apply, Fin.sum_univ_succ]
    ring
  simp [inclusion,Matrix.det_fin_two]

theorem indexRigid (d : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h : Mᵀ * lattice 1 * M = lattice d) : |M.det| = |d| := by
  have e := congrArg Matrix.det h
  rw [det_mul,det_mul,det_transpose,latticeDet,latticeDet] at e
  exact sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _) |>.mp (by rw [sq_abs,sq_abs]; nlinarith)

theorem indexWall (D : ℕ) :
    ∃ d : ℤ, 0 < d ∧ (∃ M : Matrix (Fin 2) (Fin 2) ℤ, Mᵀ * lattice 1 * M = lattice d) ∧
      ∀ M : Matrix (Fin 2) (Fin 2) ℤ, Mᵀ * lattice 1 * M = lattice d → (D : ℤ) < |M.det| := by
  refine ⟨D+1,by omega,⟨_,(realizesIndex _).1⟩,fun M h => ?_⟩
  rw [indexRigid _ M h, abs_of_pos (by omega : (0:ℤ) < D+1)]
  omega

def lorentz (K : Type*) [Field K] : Matrix (Fin 3) (Fin 3) K := !![1,0,0;0,1,0;0,0,-1]

theorem similarThree (K : Type*) [Field K] (x : Fin 3 → K) :
    x ⬝ᵥ ((3 : K) • lorentz K).mulVec x = 3 * (x ⬝ᵥ (lorentz K).mulVec x) := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem determinantWall {K : Type*} [Field K] (hn : ¬IsSquare (3 : K))
    (M : Matrix (Fin 3) (Fin 3) K) : Mᵀ * lorentz K * M ≠ (3:K) • lorentz K := by
  intro h
  have e := congrArg Matrix.det h
  have l : (lorentz K).det = -1 := by simp [lorentz, det_fin_three]
  rw [det_mul,det_mul,det_transpose,det_smul,Fintype.card_fin,l] at e
  have nz : (3:K) ≠ 0 := fun he => hn (he.symm ▸ IsSquare.zero)
  apply hn
  refine ⟨M.det / 3,?_⟩
  field_simp
  linear_combination e

theorem rationalThree : ¬IsSquare (3 : ℚ) := by norm_num

theorem padicTest (p n : ℕ) [Fact p.Prime] (h : ∀ x : ZMod (p^n), x*x ≠ 3) :
    ¬IsSquare (3 : ℚ_[p]) := by
  rintro ⟨x,hx⟩
  have hh : ‖(3 : ℚ_[p])‖ ≤ 1 := by
    exact (3 : ℤ_[p]).property
  rw [hx,norm_mul] at hh
  let z : ℤ_[p] := ⟨x,by change ‖x‖ ≤ 1; nlinarith [norm_nonneg x]⟩
  have e : z*z = 3 := PadicInt.ext hx.symm
  have m := congrArg (PadicInt.toZModPow n) e
  rw [map_mul,map_ofNat] at m
  exact h _ m

theorem threeLocal : ¬IsSquare (3 : ℚ_[3]) ∧ ¬IsSquare (3 : ℚ_[2]) :=
  ⟨padicTest 3 2 (by decide), padicTest 2 3 (by decide)⟩

end KugaSatakeCliffordLifting
