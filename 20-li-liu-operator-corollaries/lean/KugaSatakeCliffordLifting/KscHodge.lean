import KugaSatakeCliffordLifting.KscRotation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {Q : QuadraticForm K V} {R : QuadraticForm K W}
variable (p : Plane Q) [CharZero K]

def residual (i : K) (x : V) (c : K × K) :=
  x - c.1 • (p.u + i • p.v) - c.2 • (p.u + (-i) • p.v)

omit [CharZero K] in
theorem coordinateEquations (i : K) (x : V) (c : K × K) :
    (Q.IsOrtho p.u (residual p i x c) ∧ Q.IsOrtho p.v (residual p i x c)) ↔
      Q.polarBilin p.u x - 2*c.1 - 2*c.2 = 0 ∧
      Q.polarBilin p.v x - 2*i*c.1 + 2*i*c.2 = 0 := by
  have eu : Q.polarBilin p.u p.u = 2 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self,p.unitU]
    norm_num
  have ev : Q.polarBilin p.v p.v = 2 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self,p.unitV]
    norm_num
  simp only [← QuadraticMap.isOrtho_polarBilin,residual,map_sub,map_add,map_smul,smul_eq_mul,
    eu,ev,QuadraticMap.isOrtho_polarBilin.mpr p.perp,QuadraticMap.isOrtho_polarBilin.mpr p.perp.symm]
  ring_nf

theorem hodgeCoordinates (i : K) (hi : i*i = -1) (x : V) :
    ∃! c : K × K, Q.IsOrtho p.u (residual p i x c) ∧ Q.IsOrtho p.v (residual p i x c) := by
  let a := Q.polarBilin p.u x
  let b := Q.polarBilin p.v x
  refine ⟨((a-i*b)/4,(a+i*b)/4), (coordinateEquations p i x _).mpr ?_, ?_⟩
  · change a - 2*((a-i*b)/4) - 2*((a+i*b)/4) = 0 ∧
      b - 2*i*((a-i*b)/4) + 2*i*((a+i*b)/4) = 0
    exact ⟨by ring,by linear_combination b*hi⟩
  · rintro ⟨y,z⟩ he
    obtain ⟨ha,hb⟩ := (coordinateEquations p i x _).mp he
    change a - 2*y - 2*z = 0 at ha
    change b - 2*i*y + 2*i*z = 0 at hb
    apply Prod.ext
    · change y = (a-i*b)/4
      linear_combination -ha/4 + i*hb/4 + (y-z)*hi/2
    · change z = (a+i*b)/4
      linear_combination -ha/4 - i*hb/4 - (y-z)*hi/2

theorem weightLine (i : K) :
    Module.finrank K (Submodule.span K {p.u + i • p.v}) = 1 := by
  apply finrank_span_singleton
  intro e
  have he := congrArg (Q.polarBilin p.u) e
  rw [map_add,map_smul,QuadraticMap.isOrtho_polarBilin.mpr p.perp,smul_zero,add_zero,map_zero,
    QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar_self,p.unitU] at he
  norm_num at he

end KugaSatakeCliffordLifting
