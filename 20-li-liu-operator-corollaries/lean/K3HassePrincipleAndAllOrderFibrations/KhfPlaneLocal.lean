import K3HassePrincipleAndAllOrderFibrations.KhfOverlap
import K3HassePrincipleAndAllOrderFibrations.KhfBaseS
import K3HassePrincipleAndAllOrderFibrations.KhfRoots
import K3HassePrincipleAndAllOrderFibrations.KhfPrimitive

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Sextic
variable {K : Type*} [Field K]
def Soluble (K : Type*) [Field K] : Prop :=
  ∃ x y z w : K, Base x y z ∧ w^2 = form x y z

theorem byTwo {w : K} (h : w^2 = 2) : Soluble K :=
  ⟨1,0,1,3*w,by simp [Base],by unfold form; linear_combination 9*h⟩

theorem byMinusOne {w : K} (h : w^2 = -1) : Soluble K :=
  ⟨0,1,1,3*w,by simp [Base],by unfold form; linear_combination 9*h⟩

theorem byMinusTwo {w : K} (h : w^2 = -2) : Soluble K :=
  ⟨0,1,0,w,by simp [Base],by unfold form; linear_combination h⟩

theorem real : Soluble ℝ := by
  exact byTwo (Real.sq_sqrt (by norm_num))

theorem atTwo : Soluble ℚ_[2] := by
  obtain ⟨w,h⟩ := Ternary.dyadic_one (x := -159) (by rw [map_neg,map_ofNat]; decide +kernel)
  have e : (w:ℚ_[2])^2 = -159 := by simpa only [← PadicInt.Coe.ringHom_apply,map_neg,map_pow,map_one,map_ofNat] using congrArg PadicInt.Coe.ringHom h
  exact ⟨1,-2,0,w,by simp [Base],by rw [e]; norm_num [form]⟩

theorem finite (p : ℕ) [Fact p.Prime] : Soluble ℚ_[p] := by
  by_cases hp : p = 2
  · subst p; exact atTwo
  have n2 : (2:ZMod p) ≠ 0 := by simpa using ZMod.prime_ne_zero p 2 hp
  by_cases h : IsSquare (2:ZMod p)
  · obtain ⟨w,e⟩ := Surface.root_unit hp (a := 2) (by rwa [map_ofNat]) (by rwa [map_ofNat])
    exact byTwo (w := (w:ℚ_[p])) (by simpa only [← PadicInt.Coe.ringHom_apply,map_neg,map_pow,map_one,map_ofNat] using congrArg PadicInt.Coe.ringHom e)
  by_cases k : IsSquare (-1:ZMod p)
  · obtain ⟨w,e⟩ := Surface.root_unit hp (a := -1) (by simp) (by rwa [map_neg,map_one])
    exact byMinusOne (w := (w:ℚ_[p])) (by simpa only [← PadicInt.Coe.ringHom_apply,map_neg,map_pow,map_one,map_ofNat] using congrArg PadicInt.Coe.ringHom e)
  have h' : IsSquare (-2:ZMod p) := by simpa using Surface.nonsquare_mul k h
  obtain ⟨w,e⟩ := Surface.root_unit hp (a := -2) (by simpa [map_ofNat] using n2)
    (by rwa [map_neg,map_ofNat])
  exact byMinusTwo (w := (w:ℚ_[p])) (by simpa only [← PadicInt.Coe.ringHom_apply,map_neg,map_pow,map_one,map_ofNat] using congrArg PadicInt.Coe.ringHom e)

theorem rankDrop {x y z : K} (b : Base x y z)
    (h : Small (qa x y z) (qb x y z) (qc x y z) (qd x y z) (qe x y z) (qf x y z)) :
    qa x y z = (211642624238270524*x)^2 := by
  obtain ⟨u,v,w,l,m,n⟩ := h
  have e₁ := certSx x y z
  have e₂ := certSy x y z
  have e₃ := certSz x y z
  by_contra he
  simp only [minor_ab,minor_ac,minor_bc,mixA_eq,mixB_eq,mixC_eq,u,v,w,l,m,n,mul_zero,
    add_zero,mul_eq_zero,sub_eq_zero,he,false_or,pow_eq_zero_iff (by decide : 4 ≠ 0)] at e₁ e₂ e₃
  exact b ⟨e₁,e₂,e₃⟩

set_option maxHeartbeats 3000000 in
theorem table : ∀ x y z w : ZMod 4, ¬ (2*x=0 ∧ 2*y=0 ∧ 2*z=0) →
    w^2 = disc (qa x y z) (qb x y z) (qc x y z) (qd x y z) (qe x y z) (qf x y z) →
    qa x y z = 3 ∧ qb x y z = 3 ∧ (qd x y z)^2-qa x y z*qb x y z = 3 := by
  decide +kernel

theorem dyadic {x y z w : ℤ_[2]} (h : w^2 = form x y z)
    (nz : ¬ (2*PadicInt.toZModPow 2 x=0 ∧ 2*PadicInt.toZModPow 2 y=0 ∧
       2*PadicInt.toZModPow 2 z=0)) :
    PadicInt.toZModPow 2 (qa x y z) = 3 ∧ PadicInt.toZModPow 2 (ab x y z) = 3 := by
  rw [determinant] at h
  have r := congrArg (PadicInt.toZModPow 2) h
  simp only [disc,qa,qb,qc,qd,qe,qf,map_mul,map_neg,map_ofNat,map_one,map_pow,map_sub,map_add] at r
  obtain ⟨a,_,d⟩ := table _ _ _ (PadicInt.toZModPow 2 w) nz r
  rw [minor_ab]
  simpa only [qa,qb,qd,map_ofNat,map_add,map_sub,map_mul,map_neg,map_one,map_pow] using And.intro a d

end Sextic

end K3HassePrincipleAndAllOrderFibrations
