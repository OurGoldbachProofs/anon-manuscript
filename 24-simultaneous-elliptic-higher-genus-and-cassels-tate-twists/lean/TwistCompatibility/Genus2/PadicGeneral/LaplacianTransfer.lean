import TwistCompatibility.Genus2.PadicGeneral.LaplacianRadial
import TwistCompatibility.Elliptic.Padic.Depth

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral

open Matrix hiding J
open Local.Orbit (Mat J J_sq)
local notation "𝔽" => ZMod 2

namespace Laplacian

abbrev Full := Matrix (Fin 5) (Fin 5) 𝔽

def truncate : Matrix (Fin 4) (Fin 5) 𝔽 :=
  Matrix.of fun i j => if i.castSucc = j then 1 else 0

/-- Append the sum of the four coordinates. -/
def embed : Matrix (Fin 5) (Fin 4) 𝔽 :=
  truncateᵀ * J + Matrix.of fun _ _ => 1

theorem projection : embed * truncate = (1 : Full) +
    Matrix.of (fun i _ => if i = Fin.last 4 then 1 else 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem project_lap {A : Full} (ha : A.IsSymm) : embed * truncate * lap A = lap A := by
  rw [projection,add_mul,one_mul]
  have he : (Matrix.of (fun (i _ : Fin 5) => if i = Fin.last 4 then (1:𝔽) else 0)) * lap A = 0 := by
    ext i j
    have hs (k : Fin 5) : lap A k j = lap A j k := (lap_symm ha).apply j k
    simp only [Matrix.mul_apply,of_apply,hs,← Finset.mul_sum,lap_sum,mul_zero,Matrix.zero_apply]
  rw [he,add_zero]

theorem restrict_lap (A : Full) :
    truncate * lap A * embed = truncate * lap A * truncateᵀ * J := by
  have he : lap A * Matrix.of (fun (_ : Fin 5) (_ : Fin 4) => (1:𝔽)) = 0 := by
    ext i j
    simp only [Matrix.mul_apply,of_apply,mul_one,lap_sum,Matrix.zero_apply]
  rw [embed,Matrix.mul_add,← Matrix.mul_assoc,Matrix.mul_assoc truncate (lap A) (Matrix.of _),
    he,Matrix.mul_zero,add_zero]

theorem restrict_square {A : Full} (ha : embed * truncate * A = A) :
    (truncate * A * embed)^2 = truncate * A^2 * embed := by
  rw [sq,sq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc embed truncate,← Matrix.mul_assoc (embed * truncate),ha]

theorem restrict_fourth {A : Full} (ha : A.IsSymm) (h : lap A^4 = lap A^2) :
    (truncate * lap A * embed)^4 = (truncate * lap A * embed)^2 := by
  have hs : embed * truncate * lap A^2 = lap A^2 := by
    rw [sq,← Matrix.mul_assoc,project_lap ha]
  rw [pow_mul _ 2 2,restrict_square (project_lap ha),restrict_square hs,
    ← pow_mul,h]

theorem minors (A : Full) (i j : Fin 4) :
    (truncate * A * truncateᵀ) i j = A i.castSucc j.castSucc := by
  simp [Matrix.mul_apply,truncate]

variable {p : ℕ} [Fact p.Prime]

theorem radial_depths (r : Fin 5 → ℚ_[p]) : Radial r (Matrix.of (depths r)) := by
  intro i j k l he
  rw [dist_eq_norm,dist_eq_norm] at he
  exact Elliptic.Odd.parity_same he

theorem branch_lap (r : Fin 5 → ℚ_[p]) :
    columns 0 (depths r) = truncate * lap (Matrix.of (depths r)) * truncateᵀ := by
  have hs := radial_symm (radial_depths r)
  ext i j
  rw [minors]
  by_cases h : i = j
  · subst j
    simp [columns,lap,degree,depths,cl_zero]
  have hh := Fin.castSucc_injective _ |>.ne h
  simp only [columns,of_apply,h,↓reduceIte,zero_add,lap,Matrix.add_apply,
    diagonal_apply_ne _ hh,add_zero]
  exact hs.apply _ _

theorem zero_fourth (r : Fin 5 → ℚ_[p]) :
    (transfer 0 (depths r))^4 = (transfer 0 (depths r))^2 := by
  rw [transfer,branch_lap,← restrict_lap]
  exact restrict_fourth (radial_symm (radial_depths r)) (radial_fourth _ (radial_depths r))

end Laplacian

variable {p : ℕ} [Fact p.Prime]

/-- Every five-root transfer has only the primary factors X² and (X+1)²,
independently of the number and nesting of the collision discs. -/
theorem transfer_fourth (r : Fin 5 → ℚ_[p]) (t : 𝔽) :
    (transfer t (depths r)) ^ 4 = (transfer t (depths r)) ^ 2 := by
  rcases (by decide : ∀ b : 𝔽, b = 0 ∨ b = 1) t with rfl|rfl
  · exact Laplacian.zero_fourth r
  have he : transfer 1 (depths r) = transfer 0 (depths r) + 1 := by
    have hu := unit_shift 0 (depths r)
    rw [zero_add] at hu
    rw [transfer,hu,add_mul,J_sq,transfer]
  rw [he]
  exact Laplacian.fourth_sum (Commute.one_right _) (Laplacian.zero_fourth r) (by simp)

theorem transfer_isUnit (r : Fin 5 → ℚ_[p]) (t : 𝔽) :
    IsUnit (transfer t (depths r)) ↔ transfer t (depths r) ^ 2 = 1 := by
  constructor
  · intro hu
    apply (hu.pow 2).mul_right_cancel
    rw [← pow_add,transfer_fourth,one_mul]
  intro he
  rw [sq] at he
  exact ⟨⟨_,_,he,he⟩,rfl⟩

end TwistCompatibility.Genus2.PadicGeneral
