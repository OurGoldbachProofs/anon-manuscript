import K3HassePrincipleAndAllOrderFibrations.KhfOddLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Sextic
open PadicInt
variable {p : ℕ} [Fact p.Prime]

theorem Iso.padic {a b : ℤ_[p]} (h : Iso a b) : Iso (a:ℚ_[p]) (b:ℚ_[p]) := by
  obtain ⟨x,y,z,e,n⟩ := h
  refine ⟨x,y,z,?_,n.imp coe_ne_zero.mpr coe_ne_zero.mpr⟩
  simpa only [coe_pow,coe_mul,coe_add] using congrArg (fun t : ℤ_[p] => (t:ℚ_[p])) e

theorem realIso (x y z : ℝ) : Iso (qa x y z) (ab x y z) := by
  apply squareIso
  exact ⟨_,(Real.sq_sqrt (show 0 ≤ qa x y z by unfold qa; positivity)).symm.trans (sq _)⟩

theorem four : ∀ x y z : ZMod 4, x^2=3*y^2+3*z^2 →
    ¬IsUnit x ∧ ¬IsUnit y ∧ ¬IsUnit z := by
  decide +kernel

theorem anisotropic {a b : ℤ_[2]} (ha : toZModPow 2 a=3) (hb : toZModPow 2 b=3) :
    ¬Iso (a:ℚ_[2]) (b:ℚ_[2]) := by
  rintro ⟨x,y,z,e,n⟩
  let u : Fin 3 → ℚ_[2] := ![x,y,z]
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖u j‖) Finset.univ_nonempty
  have hm (j : Fin 3) : ‖u j‖ ≤ ‖u i‖ := hi j (Finset.mem_univ j)
  have hn : u i ≠ 0 := by
    intro h
    have t (j : Fin 3) : u j = 0 :=
      norm_eq_zero.mp (le_antisymm (by simpa [h] using hm j) (norm_nonneg _))
    exact n.elim (fun b => b (t 1)) (fun b => b (t 2))
  let r := (u i)⁻¹
  have bound (j : Fin 3) : ‖r*u j‖ ≤ 1 := by
    rw [norm_mul,show r = (u i)⁻¹ from rfl,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hn),mul_one]
    exact hm j
  let v (j : Fin 3) := Padic.lift (r*u j) (bound j)
  have q : (v 0)^2=a*(v 1)^2+b*(v 2)^2 := by
    apply coe_inj.mp
    simp only [coe_add,coe_mul,coe_pow,v,coe_lift]
    change (r*x)^2=(a:ℚ_[2])*(r*y)^2+(b:ℚ_[2])*(r*z)^2
    linear_combination r^2*e
  have hu : IsUnit (v i) := by
    apply PadicInt.isUnit_iff.mpr
    unfold v
    rw [norm_lift,show r = (u i)⁻¹ from rfl,inv_mul_cancel₀ hn,norm_one]
  have k := congrArg (toZModPow 2) q
  rw [map_pow,map_add,map_mul,map_mul,map_pow,map_pow,ha,hb] at k
  obtain ⟨i₀,i₁,i₂⟩ := four _ _ _ k
  have h := hu.map (toZModPow 2)
  fin_cases i
  · exact i₀ h
  · exact i₁ h
  · exact i₂ h

theorem dyadicLocal {x y z w : ℤ_[2]} (h : w^2=form x y z)
    (nz : ¬ (2*toZModPow 2 x=0 ∧ 2*toZModPow 2 y=0 ∧ 2*toZModPow 2 z=0)) :
    ¬Iso (qa x y z:ℚ_[2]) (ab x y z:ℚ_[2]) := by
  obtain ⟨a,b⟩ := dyadic h nz
  exact anisotropic a b
end Sextic

end K3HassePrincipleAndAllOrderFibrations
