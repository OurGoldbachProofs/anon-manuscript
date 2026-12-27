import QuadraticFormsAndSpinorGenera.QuaternionNorm
import QuadraticFormsAndSpinorGenera.SurfaceAdelic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Non-splitting at every moving ramified prime. -/

namespace QuadraticFormsAndSpinorGenera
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

theorem nonsplit_ratio {a d : ℤ_[p]} (hm : M.valuation = 1)
    (h : ¬ IsSquare (PadicInt.toZMod (d*a))) :
    ¬Nonempty (QAlg (M:ℚ_[p]) (a/d) ≃ₐ[ℚ_[p]] Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
  have hn : (M : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr (by rintro rfl; simp at hm)
  have hd : (d : ℚ_[p]) ≠ 0 := by
    apply PadicInt.coe_ne_zero.mpr
    rintro rfl
    exact h ⟨0,by simp⟩
  rintro ⟨e⟩
  obtain ⟨s,t,he⟩ := split_to_norm hn e
  apply ramified_not_norm hm h ((d:ℚ_[p])*s) ((d:ℚ_[p])*t)
  rw [PadicInt.coe_mul]
  rw [div_eq_iff hd] at he
  rw [he]
  ring

theorem ramified_algebra {u v x y z : ℤ_[p]} (hp : p % 8 = 5) (hm : M.valuation = 1)
    (h : On M u v x y z) (nz : Primitive u v x y z) {t : ℚ_[p]}
    (ht : Atlas (M:ℚ_[p]) u v x y z t) :
    ¬Nonempty (QAlg (M:ℚ_[p]) t ≃ₐ[ℚ_[p]] Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
  have ns := ramified hp hm h nz u (u+v) (.inl rfl) (.inl rfl)
  have hn : u*(u+v) ≠ 0 := fun e => ns ⟨0,by rw [e,map_zero,zero_mul]⟩
  have hc : Chart (u:ℚ_[p]) v ((↑(u+v) : ℚ_[p])/u) :=
    chart_ratio (.inl (PadicInt.coe_add _ _)) (.inl rfl)
      (PadicInt.coe_ne_zero.mpr (right_ne_zero_of_mul hn))
      (PadicInt.coe_ne_zero.mpr (left_ne_zero_of_mul hn))
  have hh : On (M:ℚ_[p]) u v x y z := h.map (algebraMap ℤ_[p] ℚ_[p])
  obtain ⟨e⟩ := atlas_chart_equiv hh ht hc
  rintro ⟨j⟩
  exact nonsplit_ratio hm ns ⟨e.symm.trans j⟩

theorem moving_nonsplit {L : List ℕ} (f : Factors L) (nd : L.Nodup) (hp : p ∈ L)
    {u v x y z t : ℚ_[p]} (h : On (L.prod:ℚ_[p]) u v x y z) (nz : Nonzero u v x y z)
    (ht : Atlas (L.prod:ℚ_[p]) u v x y z t) :
    ¬Nonempty (QAlg (L.prod:ℚ_[p]) t ≃ₐ[ℚ_[p]] Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
  obtain ⟨c,a,b,d,e,g,n,ha,hb,hd,he,hg,eq,prim⟩ := projective h nz
  have hm := (nat_val (p := p) L.prod).trans
    (Nat.factorization_eq_one_of_squarefree (f.squarefree nd) (f p hp).1 (List.dvd_prod hp))
  have ht' := atlas_scale c (isUnit_iff_ne_zero.mpr n) ht
  rw [← ha,← hb,← hd,← he,← hg] at ht'
  have h' : Atlas (↑(L.prod:ℤ_[p]) : ℚ_[p]) a b d e g t := by
    rw [PadicInt.coe_natCast]
    exact ht'
  rw [← PadicInt.coe_natCast]
  exact ramified_algebra (f p hp).2 hm eq prim h'

end Surface
end QuadraticFormsAndSpinorGenera
