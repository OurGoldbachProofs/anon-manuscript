import TwistCompatibility.Genus2.PadicGeneral.Transfer

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral
open Elliptic.Odd
open scoped Classical
local notation "𝔽" => ZMod 2
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y : ℚ_[p]} {z : Fin 5 → SC}
open Family (V Fiber)
open Local.Orbit (Mat J J_sq)
open Matrix hiding J
open Family.PadicH (s total row)
variable {h : ℚ_[p]}

def centered (h : ℚ_[p]) : Fin 5 → ℚ_[p] := ![-h,-1,0,1,h]

theorem centered_rhs (h d x : ℚ_[p]) :
    rhs (centered h) d x = Family.PadicH.rhs h d x := by
  simp [rhs,centered,Fin.prod_univ_succ,Family.PadicH.rhs]
  ring

def arrange (A D : Bool → SC) : Five :=
  ![D false,A false,total A D,A true,D true]

theorem arrange_factors (h d x : ℚ_[p]) (A D : Bool → SC) :
    Factors (centered h) d x (arrange A D) ↔ Family.PadicH.Factors h d x A D := by
  have hz : ∑ i, arrange A D i = 0 := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change D false + (A false + (total A D + (A true + D true))) = 0
    unfold total
    rw [add_assoc,twice,add_zero,add_comm (A false) (D false),← add_assoc,twice]
  unfold Factors
  rw [and_iff_right hz]
  simp [Family.PadicH.Factors,Fin.forall_fin_succ,Bool.forall_bool,
    s,arrange,centered,and_comm,and_left_comm,and_assoc]

theorem project_arrange (A D : Bool → SC) : project (arrange A D) = row A D := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem inverse_arrange (hz : ∑ i, z i = 0) :
    arrange (fun i => if i then z 3 else z 1) (fun i => if i then z 4 else z 0) = z := by
  ext i <;> fin_cases i <;> try rfl
  all_goals simp [arrange,total,fifth hz]; grind

theorem centered_rows (h d : ℚ_[p]) :
    project '' rows (centered h) d = Family.PadicH.rows h d := by
  ext v
  constructor
  · rintro ⟨u,⟨x,y,hy,hu⟩,rfl⟩
    rw [centered_rhs] at hy
    refine ⟨x,y,(fun i => if i then u 3 else u 1),(fun i => if i then u 4 else u 0),hy,?_,?_⟩
    · rw [← arrange_factors,inverse_arrange hu.1]
      exact hu
    rw [← project_arrange,inverse_arrange hu.1]
  rintro ⟨x,y,A,D,hy,hf,rfl⟩
  exact ⟨arrange A D,⟨x,y,by rwa [centered_rhs],(arrange_factors _ _ _ _ _).mpr hf⟩,
    project_arrange A D⟩

theorem centered_space (h d : ℚ_[p]) :
    space (centered h) d = Family.PadicH.image h d := by
  rw [space,image,Submodule.map_span,centered_rows,Family.PadicH.image]

structure Separated (h : ℚ_[p]) : Prop where
  nz : h ≠ 0
  left : h ≠ -1
  right : h ≠ 1

theorem Separated.inj (H : Separated h) : Function.Injective (centered h) := by
  have h2 : (-1 : ℚ_[p]) ≠ 1 := by norm_num
  intro i j
  have h0 := H.nz
  have h1 := H.left
  have hr := H.right
  fin_cases i <;> fin_cases j <;> simp [centered] <;> grind

end TwistCompatibility.Genus2.PadicGeneral
