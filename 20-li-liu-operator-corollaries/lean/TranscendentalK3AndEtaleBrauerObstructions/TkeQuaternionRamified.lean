import TranscendentalK3AndEtaleBrauerObstructions.TkeQuaternionNorm
import TranscendentalK3AndEtaleBrauerObstructions.TkeSurfaceAdelic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Non-splitting at every moving ramified prime. -/

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Surface

variable {p : ℕ} [Fact p.Prime] {M b : ℤ_[p]}

theorem primitive_norm {X Y : ℚ_[p]}
    (he : (b : ℚ_[p]) = X^2 - M*Y^2) :
    ∃ x y z : ℤ_[p], b*z^2 = x^2-M*y^2 ∧
      ¬ (PadicInt.toZMod x = 0 ∧ PadicInt.toZMod y = 0 ∧ PadicInt.toZMod z = 0) := by
  classical
  let S : Finset ℚ_[p] := {X,Y,1}
  obtain ⟨r,hr,hmax⟩ := S.exists_max_image (fun t => ‖t‖) ⟨1,by simp [S]⟩
  have hn : r ≠ 0 := by
    intro h
    have e := hmax 1 (by simp [S])
    norm_num [h] at e
  let t (a : ℚ_[p]) (ha : a ∈ S) : ℤ_[p] :=
    ⟨r⁻¹*a,by
      change ‖r⁻¹*a‖ ≤ 1
      rw [norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hn),mul_one]
      exact hmax _ ha⟩
  refine ⟨t X (by simp [S]),t Y (by simp [S]),t 1 (by simp [S]),?_,?_⟩
  · apply PadicInt.ext
    push_cast
    change (b:ℚ_[p]) * (r⁻¹ * 1)^2 = (r⁻¹*X)^2 - M*(r⁻¹*Y)^2
    rw [he]
    ring
  have hu (a : ℚ_[p]) (ha : a ∈ S) (h : a = r) : PadicInt.toZMod (t a ha) ≠ 0 := by
    intro g
    apply Ternary.mod_zero.mp g
    rw [PadicInt.isUnit_iff,← PadicInt.norm_coe]
    change ‖r⁻¹ * a‖ = 1
    rw [h,inv_mul_cancel₀ hn,norm_one]
  rintro ⟨hx,hy,hz⟩
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with g|g|g
  · exact hu X (by simp [S]) g.symm hx
  · exact hu Y (by simp [S]) g.symm hy
  · exact hu 1 (by simp [S]) g.symm hz

theorem ramified_not_norm (hm : M.valuation = 1) (hb : ¬ IsSquare (PadicInt.toZMod b))
    (X Y : ℚ_[p]) : (b : ℚ_[p]) ≠ X^2 - M*Y^2 := by
  intro he
  obtain ⟨x,y,z,h,nz⟩ := primitive_norm he
  have dz : PadicInt.toZMod M = 0 := by
    by_contra g
    rw [val_unit g] at hm
    contradiction
  have e := congrArg PadicInt.toZMod h
  simp only [map_mul,map_pow,map_sub,dz,zero_mul,sub_zero] at e
  obtain ⟨hx,hz⟩ := inert_zero hb (sub_eq_zero.mpr e.symm)
  have hy := ramified_cancel (w := y) hm (by
    rw [show M*y^2 = x^2-b*z^2 by linear_combination h]
    exact dvd_sub (pow_dvd_pow_of_dvd (div_red.mp hx) 2)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (div_red.mp hz) 2) _))
  exact nz ⟨hx,hy,hz⟩

end Surface
end TranscendentalK3AndEtaleBrauerObstructions
